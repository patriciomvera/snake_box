import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s41665 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1108019656671526934) (lf 1106053)) (node (lf 1035923583082487942) (lf 9371873816738053865500) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416455883) (lf 9150666037728258162766) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 7231763262812585050120) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 3219847) (lf 945846087204782116) (lf 95118293049483)) (node (lf 855780697969049742) (lf 8855256902879259574312) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 882782497342234636) (lf 14027448465) (lf 14027448465)) (node (lf 13724918087124272185396) (lf 9224470989938833129480) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 679959) (lf 6862891436130552741904) (lf 1098989367538040902) (lf 679959)) (node (lf 12416524441) (lf 9371927868729675431980) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 134148203487254) (lf 5973401673) (lf 5973401673)) (node (lf 139105067163867) (lf 9076707888363561631756) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 14832345243) (lf 9371720692151699734552) (lf 14832345243) (lf 14832345243)) (node (lf 2105533) (lf 9372026953419035902006) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 945847192018108454) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 8560199055398266290190) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 8560036932408750424090) (lf 9597689991)) (node (lf 92919941079177) (lf 6641611579735509680158) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458688581) (lf 9372026973210245202010) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579047833768) (lf 1098953083653898248) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7527046286980976582788) (lf 878300893047848976) (lf 9076897052742051069988) (lf 7527046286980976582788)) (node (lf 16174686381) (lf 9150512894450206359592) (lf 16174686381) (lf 16174686381)) (node (lf 7718232147) (lf 1157562552583929868) (lf 7718232147) (lf 7718232147)) (node (lf 69827109511255) (lf 747674506507763724) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838675991) (lf 7526983229984559317008) (lf 9224317903835385970762) (lf 5838675991)) (node (lf 4094124061) (lf 7600959373956556062766) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 84667093229594) (lf 1794139) (lf 1794139)) (node (lf 8389566525) (lf 78070023372814) (lf 8389566525) (lf 8389566525))) (node (node (lf 122606218076303) (lf 6346391615862070296604) (lf 122606218076303) (lf 122606218076303)) (node (lf 178126521466949) (lf 8855401027962940342330) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070879) (lf 1157562556342026308) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 882790193923571734) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 1125984577425817626) (lf 110511187370119)) (node (lf 163831125229612) (lf 8043618172535514284062) (lf 163831125229612) (lf 163831125229612)) (node (lf 8117504253868195217548) (lf 141296371154952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 201219084517454) (lf 7453223270889304653832) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 96217938911371) (lf 981891931620196380) (lf 7748542329347709157414) (lf 96217938911371)) (node (lf 12685058213) (lf 9297942734051098345516) (lf 12685058213) (lf 12685058213)) (node (lf 14564368595) (lf 141296774201358) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371723958) (lf 9002704739286475030540) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 972878685320454280) (lf 7527055287578597376016) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091037) (lf 8855401021365870575662) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139035) (lf 1107974029354909722) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153061709118423230) (lf 9224065669270903930894) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1315079681447624741) (lf 7895963154052764991516) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179225630408775) (lf 9371873840927309676616) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 1157559258209747018) (lf 1827025) (lf 1827025)) (node (lf 3162411) (lf 1125990074983677974) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624254603) (lf 3309935) (lf 7231871364596804927524) (lf 13624254603)) (node (lf 103365905588364) (lf 9372026940224896368670) (lf 103365905588364) (lf 103365905588364)) (node (lf 114363102478478) (lf 1157560353292206088) (lf 114363102478478) (lf 114363102478478)) (node (lf 8255365235) (lf 9076680864566774104072) (lf 8255365235) (lf 8255365235))) (node (node (lf 82209907429036952849072140) (lf 1144046259834699888) (lf 1107993268392083524) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 8043699245025388494892) (lf 16577454263) (lf 16577454263)) (node (lf 52232641470535) (lf 91262015512598) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979507) (lf 9224119711366920847372) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 120409073885339) (lf 7526974227183351070744) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956382669815962) (lf 945846090358997028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 9076545759876487626766) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613892) (lf 8855220867485170778140) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912455598217) (lf 8855419052257054507084) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876163) (lf 1157560360539963508) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 115454224416790) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597579) (lf 3195211) (lf 7231862351899992031258) (lf 1597579)) (node (lf 26940786663461) (lf 9372026939125384740892) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221707) (lf 9372081009808703979598) (lf 120410282221707) (lf 120410282221707)) (node (lf 66527500509225) (lf 8559928836122088685576) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787525) (lf 3391869) (lf 1125990074983956516) (lf 112709673787525)) (node (lf 3288719377) (lf 8855274917277769089064) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 88520081850380) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 6051171644292049518604) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295670937) (lf 7822122127965194256400) (lf 1098993765584617542) (lf 14295670937)) (node (lf 8254873627) (lf 9372080991117006307372) (lf 8254873627) (lf 8254873627)) (node (lf 8120901705) (lf 135248588226582) (lf 8120901705) (lf 8120901705)) (node (lf 140204578791611) (lf 9076743917160580661260) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 14832345229) (lf 9297942723055982067736) (lf 14832345229) (lf 14832345229)) (node (lf 1450145) (lf 8043681238323460374586) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 1157560355305472038) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 8560235084195285319694) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3318163) (lf 882790194058133530) (lf 1122313)) (node (lf 101716168335497) (lf 7527055295275178770462) (lf 101716168335497) (lf 101716168335497)) (node (lf 5167996941) (lf 9372081028500401651824) (lf 5167996941) (lf 5167996941)) (node (lf 8389533773) (lf 6125012661583527231496) (lf 8389533773) (lf 8389533773))) (node (node (lf 43433863553039) (lf 878287699444989976) (lf 7453367402570055188518) (lf 43433863553039)) (node (lf 12550856885) (lf 8855419032465845207080) (lf 12550856885) (lf 12550856885)) (node (lf 981902380739748034) (lf 693632410155433998) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69826975260727) (lf 945832893064855564) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3691241495) (lf 8043492064049366286352) (lf 9076897073632771997770) (lf 3691241495)) (node (lf 8389107765) (lf 8855355985369596788782) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 909811792090505242) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606779068) (lf 1098956382188781582) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 999903581619609742) (lf 7379409283991684235292) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125908377215173) (lf 9371927876426256826426) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587343) (lf 115459526115398) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 1044919782924828694) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001391241) (lf 3309929) (lf 9076707896060143026202) (lf 92919001391241)) (node (lf 1417261) (lf 7600977379558972555294) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 1157532865501102088) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 9076536749378697986056) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697607) (lf 878294296917508126) (lf 8560235097389424853030) (lf 113811198697607)) (node (lf 16443154597) (lf 7379535393577343860780) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 1157540562485264398) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 7600896307069098344464) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 8855419035764380090414) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 1157562553523453978) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056893) (lf 7453223274187839537166) (lf 1056893) (lf 1056893))) (node (node (lf 160532187676709) (lf 7600833263271384809500) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535120453701) (lf 8855419050058031251528) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810641) (lf 1157562556744679498) (lf 1810641) (lf 1810641)) (node (lf 3309867) (lf 945847186716147734) (lf 3309867) (lf 3309867)))) (node (node (node (lf 909811796654784651) (lf 3277173) (lf 8560036937906308562980) (lf 909811796654784651)) (node (lf 4228243495) (lf 8043555127638289121320) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 1157503178955145228) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867123) (lf 1044909887320539144) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 97316511015053) (lf 6346364587667236257808) (lf 9224281871739832057924) (lf 97316511015053)) (node (lf 3825639465) (lf 9371864818334892130348) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 107756703195158) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732068411) (lf 9002893890470824935436) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 837756402579759242) (lf 9371648634557661675544) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 499745) (lf 9150666023434607001652) (lf 499745) (lf 499745)) (node (lf 6241869853) (lf 1157560355171254308) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 7748515294555805351950) (lf 3383707) (lf 3383707))) (node (node (lf 161631833489447) (lf 7600896313666168111132) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035209) (lf 9372026965513663807564) (lf 128107132035209) (lf 128107132035209)) (node (lf 128658297356482) (lf 630578716099051528) (lf 128658297356482) (lf 128658297356482)) (node (lf 3178821) (lf 137447141326870) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 11074084997) (lf 3277139) (lf 8560027925209495666714) (lf 11074084997)) (node (lf 57727112241161) (lf 6641602572536254922782) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 8855419057754612645974) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361843598065704) (lf 693629111150755848) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 112710479093893) (lf 3359103) (lf 9076707901557701165092) (lf 112710479093893)) (node (lf 7583703081) (lf 7600959370658021179432) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 945844441829752844) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748852) (lf 7453124193896525578252) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14295670917) (lf 9150287701274697891856) (lf 1108013059601662022) (lf 14295670917)) (node (lf 138001394393243) (lf 7379535394676855488558) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 738675003700289562) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663447738) (lf 9224416948942327840780) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 34636696870927) (lf 9371765728147973521432) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 8855355991966666555450) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 107760797139012) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 9003056021156922195982) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 9002893898167406329882) (lf 40134926082057)) (node (lf 128104447385737) (lf 9150368773764572102686) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 141300398063649) (lf 114912724082885) (lf 114912724082885)) (node (lf 200119438671948) (lf 7748326140072920563720) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 1216014783430770703) (lf 878297595049787416) (lf 9076680881059448520742) (lf 1216014783430770703)) (node (lf 1523894) (lf 9372026945722454507560) (lf 1523894) (lf 1523894)) (node (lf 1744981) (lf 738678859104550926) (lf 1744981) (lf 1744981)) (node (lf 13798732086666477846582) (lf 1125976880844029964) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 1253401) (lf 6420241635954756255760) (lf 9076843034835289964626) (lf 1253401)) (node (lf 12685107373) (lf 8043708253324154880046) (lf 12685107373) (lf 12685107373)) (node (lf 104575551798932480008470554) (lf 945844442769276954) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8523833439) (lf 6125012664882062114830) (lf 8523833439) (lf 8523833439))) (node (node (lf 270361) (lf 7895918118056491204636) (lf 270361) (lf 270361)) (node (lf 125907840311429) (lf 9372062984415078187066) (lf 125907840311429) (lf 125907840311429)) (node (lf 778273) (lf 141302814277702) (lf 778273) (lf 778273)) (node (lf 3211559) (lf 747687700647411734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 6198790635083801870468) (lf 3244397) (lf 9076743924857162055706) (lf 6198790635083801870468)) (node (lf 499757) (lf 8043708244528061857822) (lf 499757) (lf 499757)) (node (lf 43435743043599) (lf 909815644542287880) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161841) (lf 7748380183268449107976) (lf 7584161841) (lf 7584161841))) (node (node (lf 7600842271574581174410) (lf 900827138461597726) (lf 9003056034351061729318) (lf 7600842271574581174410)) (node (lf 16443220149) (lf 8855274919476792344620) (lf 16443220149) (lf 16443220149)) (node (lf 14564368581) (lf 1157562552718147598) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445145505848) (lf 9002749775282748817420) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959676955) (lf 9298239956233342550032) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 9298239972726016966702) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 882795697723179044) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 9076536752677232869390) (lf 2105593) (lf 2105593))) (node (node (lf 99517145063557) (lf 9297933718055750565916) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 9372062992111659581512) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105561) (lf 1098993768604794962) (lf 2105561) (lf 2105561)) (node (lf 3506485) (lf 1125991174495322134) (lf 3506485) (lf 3506485)))) (node (node (node (lf 42334217707533) (lf 3277175) (lf 882795691616272420) (lf 42334217707533)) (node (lf 385039) (lf 7600842277067709333544) (lf 385039) (lf 385039)) (node (lf 7583965261) (lf 693631310643806220) (lf 7583965261) (lf 7583965261)) (node (lf 68727329415221) (lf 8560199052099731406856) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 97316510998665) (lf 7600743184681767469072) (lf 9224317900536851087428) (lf 97316510998665)) (node (lf 8120639513) (lf 9150512896649229615148) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 17247551510) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 945832893065248780) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983952621706) (lf 6641539518842936737816) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564861) (lf 9150485880549023481910) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1157532867514368038) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 9224254820455253835790) (lf 3244301) (lf 3244301))) (node (node (lf 127005338443943) (lf 9297996768450533867548) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044953874766045320) (lf 8855392031758801862734) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16443547845) (lf 630578719320277000) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 1107996566926999574) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 13221601413) (lf 3490133) (lf 7231871359099246788634) (lf 13221601413)) (node (lf 89464347826477860678582280) (lf 7822194193255813709854) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634058124478159274122) (lf 9372062999808240975958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063176) (lf 74771488489480) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7526974222789667537028) (lf 878287698908119056) (lf 9076743930354720194596) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 8855355982071061905448) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 1098966829160628236) (lf 6107603027) (lf 6107603027)) (node (lf 9298276040562678857908) (lf 9076437672385918910476) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 116560313385092) (lf 6420178585559972954128) (lf 1126035154961088582) (lf 116560313385092)) (node (lf 16845856923) (lf 8855274920576303972398) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 1157516374034399258) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 693632409685639182) (lf 2072701) (lf 2072701))) (node (node (lf 86441664234464075638292494) (lf 9371864807339775852568) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 8855364999165921312826) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 945863684692525124) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 9224470993237368012814) (lf 3473693) (lf 3473693)))) (node (node (node (lf 84122371432583) (lf 3162467) (lf 945840589646643226) (lf 84122371432583)) (node (lf 8560118009301034123400) (lf 9371765731446508404766) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849485) (lf 141303753916449) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751503) (lf 9224065665972369047560) (lf 8523751503) (lf 8523751503))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 1044926379994955814) (lf 87420906365063)) (node (lf 11363716799950966136868) (lf 7527055302971760164908) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230546) (lf 882794047180668942) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775308983) (lf 693631313126834188) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210760) (lf 7600833256674315042832) (lf 9224480037820018114642) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9371873826633658515502) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1044923634571608090) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889951) (lf 7748326143371455447054) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1319065) (lf 9297870667660967264284) (lf 1319065) (lf 1319065)) (node (lf 8412670170696942895236) (lf 9298077857433082495048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 663585) (lf 141304022384710) (lf 663585) (lf 663585)) (node (lf 3326247) (lf 945846087204503574) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7379454317793767399558) (lf 3211631) (lf 9224416956638909235226) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 8855419026968287068190) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 945830697196208136) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011328954544) (lf 7453367386077380771848) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 9346855575561) (lf 981891933633462330) (lf 909834881834991684) (lf 9346855575561)) (node (lf 12416639143) (lf 8043681230626878980140) (lf 12416639143) (lf 12416639143)) (node (lf 9003002018649834406084) (lf 141297579147286) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812229816) (lf 747674508655378444) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 9372080992216517935150) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 909817295487451172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 7453232281387094294542) (lf 3252619) (lf 3252619))) (node (node (lf 125906229436549) (lf 7527055294175667142684) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135164195684672269221896) (lf 9150512914241415659596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9445732885817342951584) (lf 1157562557281550418) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3350935) (lf 1044942872669356054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1207006484530167821) (lf 3449251) (lf 9002893903664964468772) (lf 1207006484530167821)) (node (lf 855780697969049742) (lf 9150368779262130241576) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 738678858970333196) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 9002956938666584981512) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 5829873768000938803216) (lf 9224471022924181962820) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9298113870836938735660) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 115459526115350) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946297033705831219258) (lf 1125976880844423180) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 85837127663781805736280076) (lf 7527046284777389129752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 9150512902146787754038) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 909818389160312865) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 1098956382189174798) (lf 3244303) (lf 3244303))) (node (node (lf 100617059360903) (lf 7600977378459460927516) (lf 100617059360903) (lf 100617059360903)) (node (lf 1486237360290627659) (lf 9298122896727891165262) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577798375) (lf 639585915353808904) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 1108000964973576214) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1138821) (lf 3457353) (lf 1126034055449444374) (lf 1138821)) (node (lf 1035927981128999046) (lf 8855401011470265925660) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129206509478091) (lf 9298239990318203011150) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642313) (lf 639585918575034376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093899) (lf 3244411) (lf 1044925280483328036) (lf 112710479093899)) (node (lf 104465350049934) (lf 9150404808059149271080) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027432137) (lf 882794047046451212) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101522781667380) (lf 9224479997138087886856) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 679963) (lf 7379400270195359711248) (lf 1107996566926999622) (lf 679963)) (node (lf 16711622809) (lf 9150666019036560490540) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 134151224066070) (lf 5973401625) (lf 5973401625)) (node (lf 139105067163835) (lf 9224281840953506480140) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 103914386186381) (lf 6715398552731947221016) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 9372062982216054931510) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 1157540564095877158) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 9002920913168100835342) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 9002758790178584969242) (lf 11208302727)) (node (lf 128104447402149) (lf 6715398556030482104350) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996997) (lf 9372081016405773746266) (lf 5167996997) (lf 5167996997)) (node (lf 9150666052578913616040) (lf 1107960283042856968) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 954870333050617872) (lf 9224471005331995918372) (lf 1171471)) (node (lf 11879653521) (lf 8855401018067335692328) (lf 11879653521) (lf 11879653521)) (node (lf 7718264915) (lf 78067540344846) (lf 7718264915) (lf 7718264915)) (node (lf 69827109511223) (lf 882782497342144524) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650343447) (lf 7600770206279531741200) (lf 9003056054142271029322) (lf 30238650343447)) (node (lf 8389107771) (lf 8855337970971087274030) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 88521021374490) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 909805195020648462) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771900802187406) (lf 6420178592157042720796) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111747322053) (lf 9371909862027747311674) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 111061479538758) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 84667093172246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 7748542322750639390746) (lf 110512261111943)) (node (lf 19998818348) (lf 8855274911780210950174) (lf 19998818348) (lf 19998818348)) (node (lf 936861435992506508) (lf 725164211529007112) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 201219084517422) (lf 7748371176069194350600) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 113810124955787) (lf 1080971123422527516) (lf 8560199068592405823526) (lf 113810124955787)) (node (lf 1548469) (lf 9371729710346070769708) (lf 1548469) (lf 1548469)) (node (lf 121510330785989) (lf 909815644944941070) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371592886) (lf 9076491715581447454732) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1269787) (lf 7600842263873569800208) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 9150548926545760272430) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 1107970179386490906) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708849987774) (lf 6125057700878335901710) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1315079681447624741) (lf 6420241642551826022428) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 8855401035659521736776) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 1107996569813041226) (lf 2105567) (lf 2105567)) (node (lf 3195179) (lf 882796790993436694) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10403045515) (lf 3342703) (lf 747687702794911780) (lf 10403045515)) (node (lf 103365704188044) (lf 9372080983420424912926) (lf 103365704188044) (lf 103365704188044)) (node (lf 999913480378728590) (lf 1157562552315494408) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7986896979) (lf 9224254817156718952456) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907429036952849072136) (lf 1144052856904466556) (lf 1126007667170000964) (lf 82209907429036952849072136)) (node (lf 16577388711) (lf 8855355984270085161004) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907539) (lf 91270269943830) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979483) (lf 882782497476739084) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008776331) (lf 7600761203478323494936) (lf 102815008776331) (lf 102815008776331)) (node (lf 516157) (lf 8855364995867386429492) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1157540563961659428) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 9224119712466432475150) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049348) (lf 9371729701549977747484) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107668906181) (lf 9298140910026889052236) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 1157562559563251828) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 127550328717334) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 106661890015364) (lf 3244363) (lf 738675005982015514) (lf 106661890015364)) (node (lf 31338833174565) (lf 9372080982320913285148) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 9150666041026793046100) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068098120) (lf 9002650693891923230728) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 95118293082253) (lf 3416479) (lf 7748542328248197529636) (lf 95118293082253)) (node (lf 3288703017) (lf 9150422822457658785832) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 141296639983628) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461493) (lf 6124958620587021942796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147990661) (lf 7895909104260166680592) (lf 1108000964973576262) (lf 12147990661)) (node (lf 11585104751533025091610) (lf 7600878309163263246382) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 141303753916438) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 9224317869750525509644) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8117414157133615939724) (lf 9371729699350954491928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 8855337977568157040698) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 1125991177113255974) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 9002956941965119864846) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 7453367395972985421850) (lf 22541666230281)) (node (lf 128104447402121) (lf 7600842271570151194654) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436448837) (lf 9372081032898448162936) (lf 5436448837) (lf 5436448837)) (node (lf 8389533741) (lf 7231817306008113594376) (lf 8389533741) (lf 8389533741))) (node (node (lf 43433863667727) (lf 878288798956634136) (lf 7748515307749944885286) (lf 43433863667727)) (node (lf 12483739828) (lf 9150566937645734903848) (lf 12483739828) (lf 12483739828)) (node (lf 117661972979906) (lf 725164211931660302) (lf 117661972979906) (lf 117661972979906)) (node (lf 65428660084791) (lf 1044912086343401484) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5838725143) (lf 8855148803294062952464) (lf 9224471026222716846154) (lf 5838725143)) (node (lf 8389107757) (lf 9298077843139431333934) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 909815645750247450) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609204125884) (lf 1107963581577740302) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1318945) (lf 7526983236581629083676) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 9150666026733141884986) (lf 117111478853765) (lf 117111478853765)) (node (lf 14966972575) (lf 115457378631750) (lf 14966972575) (lf 14966972575)) (node (lf 3309861) (lf 1098962979258581014) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187435657) (lf 3342697) (lf 9224281848650087874586) (lf 110511187435657)) (node (lf 401453) (lf 7896125284738862252062) (lf 401453) (lf 401453)) (node (lf 1695823) (lf 74771488579592) (lf 1695823) (lf 1695823)) (node (lf 925801) (lf 9224110701968642834440) (lf 925801) (lf 925801))) (node (node (lf 6420178585566483398790) (lf 878296495940796446) (lf 9002956955159259398182) (lf 6420178585566483398790)) (node (lf 2007221) (lf 7527109346167288709164) (lf 2007221) (lf 2007221)) (node (lf 14295916741) (lf 1157552657113350158) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393833) (lf 738667309400621068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959660571) (lf 7527172381168909221904) (lf 3959660571) (lf 3959660571)) (node (lf 4228243487) (lf 9298140893534214635566) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 747687700647411745) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056889) (lf 7748371179367729233934) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681447624741) (lf 7895981168451274506268) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 48933166964805) (lf 9150666034429723279432) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 1044950569250865185) (lf 2105565) (lf 2105565)) (node (lf 3326251) (lf 1044926379994693654) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1155085) (lf 3162487) (lf 9002758795676143108132) (lf 1155085)) (node (lf 3154436111) (lf 8855211866882985787432) (lf 3154436111) (lf 3154436111)) (node (lf 5436465225) (lf 76968028717068) (lf 5436465225) (lf 5436465225)) (node (lf 66528306159701) (lf 1098953083654291464) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114908697059469) (lf 6420151563962208682000) (lf 8560235113882099269700) (lf 114908697059469)) (node (lf 3825639449) (lf 7896134299634698403884) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 107762944606230) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 9076680866765797359628) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981871590655615114) (lf 6198817661073102192664) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 466977) (lf 9298239976024551850036) (lf 466977) (lf 466977)) (node (lf 6241820749) (lf 1125990077601628196) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 8560172033800502018062) (lf 3178761) (lf 3178761))) (node (node (lf 161631833538599) (lf 7896044218846057807900) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906121) (lf 9298276018015710412876) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 5682227753418909384712) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 945866977925742614) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13221568645) (lf 3293523) (lf 9002749782979330211866) (lf 13221568645)) (node (lf 57727112224777) (lf 7379472335485979164702) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043708269824413548682) (lf 9150666042126304673878) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835915977) (lf 738665108095549448) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835717) (lf 3383707) (lf 9224281854147646013476) (lf 112711552835717)) (node (lf 7583703057) (lf 7896107275837910876200) (lf 7583703057) (lf 7583703057)) (node (lf 63227757764691) (lf 945832896219463692) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982617780) (lf 7748272099076415275020) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 98966516727940) (lf 9371648630159615164432) (lf 1126027458379579462) (lf 98966516727940)) (node (lf 12819325083) (lf 7527109347266800336942) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 738678859909857306) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 9076897039547911536652) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915343) (lf 7600896311467144855576) (lf 52228882915343) (lf 52228882915343)) (node (lf 1663171) (lf 9298077849736501100602) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 141300398080068) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 9076842997451894620174) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188989885655154697) (lf 3490145) (lf 9076680874462378754074) (lf 1188989885655154697)) (node (lf 128104984289417) (lf 9297942726354516951070) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082829) (lf 141300800765985) (lf 114912724082829) (lf 114912724082829)) (node (lf 200119438671916) (lf 8559982879317617229832) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 87420906365067) (lf 878300893584719896) (lf 9224254833649393369126) (lf 87420906365067)) (node (lf 1482805) (lf 9372062974519473537064) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1157515273717448718) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798705064518622036022) (lf 6051225687487578062860) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 48929945346057) (lf 6862963493724590800912) (lf 9224416987425234813010) (lf 48929945346057)) (node (lf 12685107357) (lf 8855364992568851546158) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 945840592800858138) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523833407) (lf 7231817309306648477710) (lf 8523833407) (lf 8523833407))) (node (node (lf 270353) (lf 8043492070646436053020) (lf 270353) (lf 270353)) (node (lf 8412670172896167502018) (lf 7896125307828606435400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761937) (lf 141303619682374) (lf 761937) (lf 761937)) (node (lf 3227943) (lf 882795691481792534) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379382255801213173892) (lf 3309933) (lf 9224317877447106904090) (lf 7379382255801213173892)) (node (lf 368653) (lf 8855364983772758523934) (lf 368653) (lf 368653)) (node (lf 6375989323) (lf 1157536164036034568) (lf 6375989323) (lf 6375989323)) (node (lf 140753663492304) (lf 9002758780282980319240) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 7600842271574581174406) (lf 918841536971112478) (lf 9076897053841562697766) (lf 7600842271574581174406)) (node (lf 16443154597) (lf 9297996777246626889772) (lf 16443154597) (lf 16443154597)) (node (lf 16443449557) (lf 84664610144278) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955257345633878072) (lf 9076536751577721241612) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107160603) (lf 9372026932528314974224) (lf 6107160603) (lf 6107160603)) (node (lf 12819325103) (lf 9372026949020989390894) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 1157532867380150308) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 9224110705267177717774) (lf 2105585) (lf 2105585))) (node (node (lf 125906229469349) (lf 9371720694350722990108) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 9372081006510169096264) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 1157559258746617938) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 107756837699606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217805837) (lf 3309943) (lf 7453367401470543560740) (lf 42334217805837)) (node (lf 3154436111) (lf 7895990182247599030312) (lf 3154436111) (lf 3154436111)) (node (lf 5436448785) (lf 725164211797442572) (lf 5436448785) (lf 5436448785)) (node (lf 64329148440629) (lf 9002920909869565952008) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 114908697043081) (lf 7895891089861657165840) (lf 9076843027138708570180) (lf 114908697043081)) (node (lf 12416639157) (lf 9298086849239174463532) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 111055640731670) (lf 135804653068499) (lf 135804653068499)) (node (lf 67627683373115) (lf 1044912086343794700) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 1286173) (lf 6862900447727854010392) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 9371846809433940754486) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 91264163037217) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 909805195021041678) (lf 3293453) (lf 3293453))) (node (node (lf 100616656707719) (lf 9371783744745506291740) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443753096) (lf 8043744299713359953998) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 7748263089678137262088) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 1126010965704917014) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1351813) (lf 3539285) (lf 747682205236772890) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 8855211861385427648542) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 9372081014206750490710) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 909801896485765128) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7527046280383705464964) (lf 878288798419763216) (lf 9224317882944665042980) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 9298077839840896450600) (lf 16174686383) (lf 16174686383)) (node (lf 7718215763) (lf 1157559254048997388) (lf 7718215763) (lf 7718215763)) (node (lf 2023543) (lf 9224011624975863758860) (lf 2023543) (lf 2023543))) (node (node (lf 116560313417860) (lf 6641539514444890226704) (lf 8560235117180634153034) (lf 116560313417860)) (node (lf 1126004373065261210) (lf 9150422825756193669166) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 882790193923629082) (lf 16711885001) (lf 16711885001)) (node (lf 8389615733) (lf 738668406630432782) (lf 8389615733) (lf 8389615733))) (node (node (lf 86441664369572614550798358) (lf 9372026936926361485336) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857270853) (lf 9298086856935755857978) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 1157552660737228868) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 9224480000436622770190) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454791) (lf 3195235) (lf 1044919782925189146) (lf 92918464454791)) (node (lf 8560118009301034107016) (lf 7379535385880762466334) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724033677) (lf 725156514947497992) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751471) (lf 6125057697579801018376) (lf 8523751471) (lf 8523751471))) (node (node (lf 113809185431687) (lf 900827138327379996) (lf 1098969576328708134) (lf 113809185431687)) (node (lf 12416622757) (lf 7600842279266732589100) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230532) (lf 1157532865903755278) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310192311) (lf 7453178237092054122508) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028833030774792) (lf 8043555114444149587984) (lf 9224471042715391262824) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 8855392014166615818286) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 1157552657918656538) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118619870) (lf 8559982882616152113166) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319057) (lf 9371657643955939688476) (lf 1319057) (lf 1319057)) (node (lf 8412670172895966150788) (lf 9371864833728054919240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106390194915959185433296928) (lf 1157540566511796298) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408169) (lf 1044925280483049494) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7379454317793767399556) (lf 3244399) (lf 9076897047244492931098) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 9298140884738121613342) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 1157540562082611208) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986913395) (lf 7748515291257270468616) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 981902379597906006) (lf 945863679390826564) (lf 44531361898509)) (node (lf 16577405111) (lf 8855337969871575646252) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 90162369667094) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 7748380185467472363532) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194837147) (lf 6420169582758764707864) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 9371765743541136310324) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 1157536165915082788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 7748380186566983991310) (lf 3318163) (lf 3318163))) (node (node (lf 810742502202318980) (lf 7600842270470639566876) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485877768) (lf 9298086866831360507980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2900082) (lf 1157559260223012968) (lf 2900082) (lf 2900082)) (node (lf 3375425) (lf 1107993268392067094) (lf 3375425) (lf 3375425)))) (node (node (node (lf 86321394720907) (lf 3473785) (lf 9076680879959936892964) (lf 86321394720907)) (node (lf 104465417232550) (lf 9297942731852075089960) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027448525) (lf 1157515273583230988) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 9076743914961557405704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850312) (lf 6198808649475800924176) (lf 9224480030123436720196) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 8855401020266358947884) (lf 12416622761) (lf 12416622761)) (node (lf 135254427492562) (lf 141301337702422) (lf 135254427492562) (lf 135254427492562)) (node (lf 13946306040905085960250) (lf 7748542315054057996300) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 10478164998020239958028) (lf 7822194189957278826520) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 9371900852629469298742) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 909818394999078950) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 1107963581578133518) (lf 3293455) (lf 3293455))) (node (node (lf 127005875364007) (lf 9371864809538799108124) (lf 127005875364007) (lf 127005875364007)) (node (lf 181424653697099) (lf 9371909873022863589454) (lf 181424653697099) (lf 181424653697099)) (node (lf 15638257831) (lf 5682236760618164142088) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 1126015363751493654) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1138823) (lf 3539273) (lf 1126035154961088534) (lf 1138823)) (node (lf 1035927981531652230) (lf 8855419025868775440412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455051) (lf 9372026966613175435342) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642281) (lf 7453124191697502322696) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835723) (lf 3277179) (lf 1098968476817080356) (lf 112711552835723)) (node (lf 1450033) (lf 9371765736944066543656) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 1157532865769537548) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 639588114377064460) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147990681) (lf 7526974222785304559632) (lf 1126010965704917062) (lf 12147990681)) (node (lf 1531963) (lf 9298239971626505338924) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 141303619682326) (lf 5973385289) (lf 5973385289)) (node (lf 139105067032763) (lf 8560235083095773691916) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 121506572230797) (lf 7600842268271616311320) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515681) (lf 9372080996614564446262) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 1157552658723962918) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 9076707889463073259534) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 9076545766473557393434) (lf 11208351879)) (node (lf 97318121824393) (lf 6862972508620426952734) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 9298276037806919712880) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1125974681820774408) (lf 16846250187) (lf 16846250187))) (node (node (lf 25840603766799) (lf 963877532305375248) (lf 9224480012531250675748) (lf 25840603766799)) (node (lf 16174686377) (lf 9150548923247225389096) (lf 16174686377) (lf 16174686377)) (node (lf 12470512453668972429395) (lf 88520215674894) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528440148023) (lf 76970511745036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47830836387863) (lf 7822131135164449013776) (lf 9076843030437243453514) (lf 47830836387863)) (node (lf 4094074925) (lf 9150485876150976970798) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 84671052955674) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975708) (lf 945833992576483342) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 999903581619609754) (lf 6641539521041959993372) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125907840344261) (lf 8855419042361449857082) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 141300800766022) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 909811792090447894) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432581) (lf 3178857) (lf 8560199061995336056858) (lf 84122371432581)) (node (lf 19998916652) (lf 9297996769550045495326) (lf 19998916652) (lf 19998916652)) (node (lf 990906280989769868) (lf 747686057956655112) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 201218144714798) (lf 8560027915313891016712) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 96217938911367) (lf 1135014318951071772) (lf 9002920926362240368678) (lf 96217938911367)) (node (lf 16443220149) (lf 7527091331768779194412) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206611) (lf 1157536164438687758) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117028512710705334) (lf 9224065668171392303116) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2080612379) (lf 8855220860888101011472) (lf 2080612379) (lf 2080612379)) (node (lf 4228341791) (lf 9298122879135705120814) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 1157560354500165658) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105473) (lf 7231862345302922264590) (lf 2105473) (lf 2105473))) (node (node (lf 160531650773029) (lf 7379472334386467536924) (lf 160531650773029) (lf 160531650773029)) (node (lf 179226167328839) (lf 9150548940839411433544) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 1157560357721391178) (lf 1826977) (lf 1826977)) (node (lf 3244331) (lf 91264163037206) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13624270987) (lf 3482023) (lf 7453232293481722200100) (lf 13624270987)) (node (lf 846773498580074636) (lf 6420241649148895789096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122059751022734) (lf 639588115115261964) (lf 122059751022734) (lf 122059751022734)) (node (lf 8255332435) (lf 909801896486158344) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907429036952849055752) (lf 5756068777307456864272) (lf 7748542345840383574084) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 9150503889449974857772) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003847) (lf 91268122460182) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 7453367388276404027404) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073901723) (lf 7895909108658213191704) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 8855392017465150701620) (lf 516129) (lf 516129)) (node (lf 6241869901) (lf 1157552658589745188) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 882783596988366862) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 9371765730346996776988) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 9150666036628746534988) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892547) (lf 1157562559697469558) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 134148203790358) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 9463472261) (lf 3293515) (lf 7453223280784909303834) (lf 9463472261)) (node (lf 22542605918217) (lf 6346436652957855711262) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 9298239993616737894484) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361844068098088) (lf 9076437670186895654920) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 112710479126669) (lf 3441021) (lf 8560199067492894195748) (lf 112710479126669)) (node (lf 3288702993) (lf 9371783751342576058408) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 909815644810723340) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 7231763265011608305676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295474309) (lf 8043483056850111528976) (lf 1126015363751493702) (lf 14295474309)) (node (lf 12685107355) (lf 7896026214343152943150) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 137449758998550) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 9003056020057410568204) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1302559) (lf 7527091320773662916632) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 9298059835337991585850) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 1157562554328760358) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 9076743918260092289038) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 7748515301152875118618) (lf 40133852274697)) (node (lf 97318121808009) (lf 7822203200455068467230) (lf 97318121808009) (lf 97318121808009)) (node (lf 6241755205) (lf 10805583894) (lf 6241755205) (lf 6241755205)) (node (lf 7583932461) (lf 693629114103578632) (lf 7583932461) (lf 7583932461))) (node (node (lf 1215997190170869775) (lf 878294296514854936) (lf 8560172046994641551398) (lf 1215997190170869775)) (node (lf 1491124) (lf 9150666016837537234984) (lf 1491124) (lf 1491124)) (node (lf 119860996235458) (lf 1157509776159227918) (lf 119860996235458) (lf 119860996235458)) (node (lf 69826975031351) (lf 1098955282677153804) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 9297870661063897497616) (lf 9224480033421971603530) (lf 5838921751)) (node (lf 8389107741) (lf 9371864819434403758126) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1157536165243994138) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 1125977980355657742) (lf 2089087) (lf 2089087))) (node (node (lf 270367) (lf 7600770212876601507868) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 9298239979323086733370) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 141301337702470) (lf 17114587295) (lf 17114587295)) (node (lf 3326245) (lf 1107970178647539734) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261177481) (lf 3178861) (lf 8560235090792355086362) (lf 110512261177481)) (node (lf 3020201997) (lf 8855355976573503766558) (lf 3020201997) (lf 3020201997)) (node (lf 52232104534087) (lf 74775448305672) (lf 52232104534087) (lf 52232104534087)) (node (lf 925777) (lf 7231871349203642138632) (lf 925777) (lf 925777))) (node (node (lf 7600770206283894702214) (lf 878300893987373086) (lf 9076743931454231822374) (lf 7600770206283894702214)) (node (lf 16443187381) (lf 7600896322462261133356) (lf 16443187381) (lf 16443187381)) (node (lf 16443416787) (lf 1157559254183215118) (lf 16443416787) (lf 16443416787)) (node (lf 66528440295481) (lf 7453223273088327909388) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107144219) (lf 7600977371862391160848) (lf 6107144219) (lf 6107144219)) (node (lf 8523341871) (lf 9371927869829187059758) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356763) (lf 1157516374705487908) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 8560027918612425900046) (lf 2105599) (lf 2105599))) (node (node (lf 99517413531813) (lf 8043555121041219354652) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 9298239987019668127816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 1044950570928767058) (lf 1810593) (lf 1810593)) (node (lf 3391797) (lf 1098969576328445974) (lf 3391797) (lf 3391797)))) (node (node (node (lf 24740957921293) (lf 3211639) (lf 9076545771971115532324) (lf 24740957921293)) (node (lf 385063) (lf 6862972514117985091624) (lf 385063) (lf 385063)) (node (lf 5436465169) (lf 88520081457164) (lf 5436465169) (lf 5436465169)) (node (lf 66528306159669) (lf 1125974681821167624) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 97316511015049) (lf 6862873421732043227152) (lf 9002956971651933814852) (lf 97316511015049)) (node (lf 8120639541) (lf 8043708252224643252268) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 4697890838) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243696219) (lf 9224254819355742208012) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 981886983952629915) (lf 6346391613663047041048) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 401441) (lf 9372026952319524274228) (lf 401441) (lf 401441)) (node (lf 8389369941) (lf 1157562554194542628) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9002893891570336563214) (lf 3211529) (lf 3211529))) (node (node (lf 100617059377319) (lf 8043618171436002656284) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874766045380) (lf 9372062994310682837068) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638241477) (lf 6124949611188743929864) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 1044946171204288534) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1155205) (lf 3391829) (lf 9076536759274302636058) (lf 1155205)) (node (lf 57728185999369) (lf 7527046288075924013086) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 9298239994716249522262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 747672307484508168) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552966797) (lf 3506559) (lf 8560235096289913225252) (lf 112711552966797)) (node (lf 11879702701) (lf 8043681228427855724584) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1157540562351046668) (lf 5839167571) (lf 5839167571)) (node (lf 1117027413064843444) (lf 8559928838321111941132) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 116558702772356) (lf 6198817656675055681552) (lf 1108019656671526982) (lf 116558702772356)) (node (lf 16845889723) (lf 7600896323561772761134) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 1157515274522755098) (lf 14564368585) (lf 14564368585)) (node (lf 1135045110511911098) (lf 9224470992137856385036) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 34636696838159) (lf 8855274908481676066840) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 7896134307331279798330) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 909834887673495620) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 9224416950041839468558) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989886728896521) (lf 3514795) (lf 9224254827052323602458) (lf 1188989886728896521)) (node (lf 6789194545579406164104) (lf 9371729702649489375262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849541) (lf 141302814277665) (lf 121509793849541) (lf 121509793849541)) (node (lf 200118633070636) (lf 9002704737087451774984) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 96216999387275) (lf 878304192119652376) (lf 909818389160575014) (lf 96216999387275)) (node (lf 64325524299813) (lf 9372080988917983051816) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327403610181) (lf 1157516373229092878) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386258998) (lf 6125012663782550487052) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10330573015638421454856) (lf 7379472327789397770256) (lf 9076897078030818508882) (lf 10330573015638421454856)) (node (lf 16980091067) (lf 9150512897748741242926) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 1157540563290570778) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800639) (lf 693632412638461966) (lf 8523800639) (lf 8523800639))) (node (node (lf 1319071) (lf 8855148809891132719132) (lf 1319071) (lf 1319071)) (node (lf 7822338331541218279556) (lf 8855355999663247949896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761889) (lf 141303753916486) (lf 761889) (lf 761889)) (node (lf 3260711) (lf 90164651393046) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7379454313395251101828) (lf 3342701) (lf 9003056027753991962650) (lf 7379454313395251101828)) (node (lf 3020201997) (lf 9298086841542593069086) (lf 3020201997) (lf 3020201997)) (node (lf 5302214671) (lf 945830694041690120) (lf 5302214671) (lf 5302214671)) (node (lf 140753663492272) (lf 9224119709167897591816) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 7600842271574514024582) (lf 954870333990141982) (lf 9224471006431507546150) (lf 7600842271574514024582)) (node (lf 1499191) (lf 9371783753541599313964) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 88521021014038) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554793) (lf 9224110704167666089996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738740763) (lf 9372080975723843518480) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 9298276001523035996206) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 90164651393057) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 7231871352502177021966) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499013) (lf 6862972507520915324956) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 8043708269816829296716) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 1157560358258262098) (lf 2105553) (lf 2105553)) (node (lf 3506491) (lf 909834881834975254) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1206988891270283277) (lf 3408249) (lf 7748515306650433257508) (lf 1206988891270283277)) (node (lf 97318524477583) (lf 8043564134837543878696) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 1157509776025010188) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 9224281838754483224584) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114910844559501) (lf 8855121781696298680336) (lf 9224416979728653418564) (lf 114910844559501)) (node (lf 12416639145) (lf 9371873825534146887724) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101266) (lf 111061479538710) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306041455445950554) (lf 1098955282677547020) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 33537051025421) (lf 7526983234382605828120) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 9371864823832450269238) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 91270270205990) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 945833992576876558) (lf 3326221) (lf 3326221))) (node (node (lf 127005875314855) (lf 7527172387765978988572) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 8559919828922833928200) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 1044950569250865174) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1613957) (lf 3424599) (lf 7453232287984164061210) (lf 1613957)) (node (lf 97318121824421) (lf 9297933719155262193694) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 9150666044325327929434) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855486620552901755048) (lf 945830694041600008) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7527046286980976582794) (lf 878294295977984016) (lf 9003056033251550101540) (lf 7527046286980976582794)) (node (lf 11879686313) (lf 9371864816135868874792) (lf 11879686313) (lf 11879686313)) (node (lf 63228026216531) (lf 1157560353560641548) (lf 63228026216531) (lf 63228026216531)) (node (lf 69827109511283) (lf 693631310174011404) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 2080579607) (lf 6862900443329807499280) (lf 9002956974950468698186) (lf 2080579607)) (node (lf 4094124085) (lf 9297996778346138517550) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 882794047985975322) (lf 14564270233) (lf 14564270233)) (node (lf 8389615709) (lf 747675606019391502) (lf 8389615709) (lf 8389615709))) (node (node (lf 86441664369572614550798350) (lf 9372080980121890029592) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178125984563269) (lf 9371873833230728282170) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070927) (lf 1157559257807093828) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 738675003700232214) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110510650499207) (lf 3228003) (lf 1098962979258941466) (lf 110510650499207)) (node (lf 3959808045) (lf 7527109338470707314718) (lf 3959808045) (lf 3959808045)) (node (lf 121509793800333) (lf 1157502079175065608) (lf 121509793800333) (lf 121509793800333)) (node (lf 7583948847) (lf 7231862342004387381256) (lf 7583948847) (lf 7583948847))) (node (node (lf 113810124972175) (lf 927848736091652124) (lf 1107976775717666854) (lf 113810124972175)) (node (lf 1515701) (lf 8043564137036567134252) (lf 1515701) (lf 1515701)) (node (lf 119311307530437) (lf 78070023462926) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805189939383) (lf 7748326142271943819276) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416393353) (lf 9297933711458680799248) (lf 9224480049914646020200) (lf 12416393353)) (node (lf 12684992669) (lf 9150539919346505515054) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 1157559254988521498) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061709118619838) (lf 9002704740385986658318) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1351717) (lf 6420223628153316507676) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 8855365006862502707272) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 1044946171204288545) (lf 1827037) (lf 1827037)) (node (lf 3457321) (lf 1098968476816801814) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597722763) (lf 3260783) (lf 9224470999834437779482) (lf 9597722763)) (node (lf 103365905588388) (lf 9371927861033094037534) (lf 103365905588388) (lf 103365905588388)) (node (lf 122059751022794) (lf 1157552656710696968) (lf 122059751022794) (lf 122059751022794)) (node (lf 8255348851) (lf 8560172030501967134728) (lf 8255348851) (lf 8255348851))) (node (node (lf 44531361898505) (lf 1144031966183538774) (lf 1044942872669372484) (lf 44531361898505)) (node (lf 135802102669479) (lf 9150485875051465343020) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254355) (lf 90170758299670) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854496202495295672) (lf 8560036924712169029644) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102814874558603) (lf 6862891440528599253016) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325175) (lf 8855274923874838855732) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 945846087204503585) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 8560036925811680657422) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631073957) (lf 7895990175650529263644) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485861384) (lf 9371900864724097204300) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892581) (lf 1157560359734657128) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 1126007667169984534) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95117487743115) (lf 3506553) (lf 9224254832549881741348) (lf 95117487743115)) (node (lf 96768768655502) (lf 9371729708147047514152) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027448521) (lf 747686058225090572) (lf 14027448521) (lf 14027448521)) (node (lf 13724936103172250681428) (lf 9224317867551502254088) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7674638256168252833928) (lf 6346382602065745772560) (lf 945866977925742662) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 8855419034664868462636) (lf 12416622745) (lf 12416622745)) (node (lf 135254830153943) (lf 127554154201110) (lf 135254830153943) (lf 135254830153943)) (node (lf 140204713140459) (lf 8560199054298754662412) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10537361549) (lf 7895981166252251250712) (lf 10537361549) (lf 10537361549)) (node (lf 1548465) (lf 8855419040162426601526) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 909818392851595302) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 1125977980356050958) (lf 3326223) (lf 3326223))) (node (node (lf 819750800968704134) (lf 7896134290838605381660) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 181425459003467) (lf 8855419053356566134862) (lf 181425459003467) (lf 181425459003467)) (node (lf 16577781927) (lf 6051171642093026263048) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 1108013059601661974) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1597575) (lf 3162443) (lf 6125057707475405668378) (lf 1597575)) (node (lf 1384489) (lf 9371927859933582409756) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 9372062995410194464846) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 7748272096877392019464) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720901) (lf 3375485) (lf 1107975676206039076) (lf 86321394720901)) (node (lf 3288719401) (lf 7379535391378320605224) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 76970511835148) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205941) (lf 5682236762817187397644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295474329) (lf 7600761199080276983824) (lf 1044950569250865222) (lf 14295474329)) (node (lf 4094124059) (lf 9372026947921477763116) (lf 4094124059) (lf 4094124059)) (node (lf 8120901717) (lf 135247849332758) (lf 8120901717) (lf 8120901717)) (node (lf 140204578791643) (lf 9002956940865608237068) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 12684861581) (lf 8855220865286147522584) (lf 12684861581) (lf 12684861581)) (node (lf 2105529) (lf 7527172404258653405242) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 1157559255793827878) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 9224281842053018107918) (lf 3490065) (lf 3490065)))) (node (node (node (lf 91268995678343) (lf 3539291) (lf 9224119719063502241818) (lf 91268995678343)) (node (lf 128104984289447) (lf 7379481342685233922078) (lf 128104984289447) (lf 128104984289447)) (node (lf 6241755211) (lf 9372063014101892137072) (lf 6241755211) (lf 6241755211)) (node (lf 16779141322) (lf 6051225685288554807304) (lf 16779141322) (lf 16779141322))) (node (node (lf 43432789811215) (lf 981891930814890000) (lf 882796791127900198) (lf 43432789811215)) (node (lf 16174686353) (lf 9371909852132142661672) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 141296773808142) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975260759) (lf 909804095509020684) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832447000599) (lf 7895918111459421437968) (lf 9224416983027188301898) (lf 47832447000599)) (node (lf 4094074909) (lf 9371846805035894243374) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 141297579507738) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975676) (lf 1044913185855029262) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627843104910) (lf 6862900449926877265948) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 9298140900131284402234) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 115454224416801) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 945840589646282774) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261111941) (lf 3211625) (lf 9002920919765170602010) (lf 110512261111941)) (node (lf 19998916654) (lf 9371783745845017919518) (lf 19998916654) (lf 19998916654)) (node (lf 990904631520952460) (lf 1157516372826439688) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 201219084238894) (lf 9002749773083725561864) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 113810124955783) (lf 1144021518205829148) (lf 9224281855247157641254) (lf 113810124955783)) (node (lf 1482917) (lf 9371765739143089799212) (lf 1482917) (lf 1482917)) (node (lf 14832804051) (lf 945844441963970574) (lf 14832804051) (lf 14832804051)) (node (lf 1144050110474928310) (lf 6125057699778824273932) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 32437673631771) (lf 9371765723749927010320) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 9371909855430677545006) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 1125988427864424474) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056895) (lf 738668408912248846) (lf 1056895) (lf 1056895))) (node (node (lf 160532187643941) (lf 7527046286976412385308) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 9371909869724328706120) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 1126010968322555978) (lf 1810649) (lf 1810649)) (node (lf 3260715) (lf 909818389160312854) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624369291) (lf 3178869) (lf 7748380198661611896868) (lf 13624369291)) (node (lf 1433647) (lf 6862963506918730334248) (lf 1433647) (lf 1433647)) (node (lf 122059683872910) (lf 725157614727577612) (lf 122059683872910) (lf 122059683872910)) (node (lf 2007157) (lf 945830694041993224) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 5829855753602429288464) (lf 9076707919149887209540) (lf 79724190736521)) (node (lf 8120639543) (lf 9298077842039919706156) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 141298384551958) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732068443) (lf 7748515293456293724172) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 120409073868939) (lf 8855139800492854706200) (lf 120409073868939) (lf 120409073868939)) (node (lf 499761) (lf 8855419039062914973748) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 1157559255659610148) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 7453367389375915655182) (lf 3547567) (lf 3547567))) (node (node (lf 161631296618535) (lf 7379535384781250838556) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595131529) (lf 9298239989218691383372) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 5239505895649074839560) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 135247849635862) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1122437) (lf 3342667) (lf 7748371185964799000602) (lf 1122437)) (node (lf 57727112241189) (lf 6420241643651337650206) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314768011) (lf 9372026969911710318676) (lf 129207314768011) (lf 129207314768011)) (node (lf 1621357445551554600) (lf 9224011622776840503304) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 112711552868493) (lf 3506557) (lf 9002920925262728740900) (lf 112711552868493)) (node (lf 3288670225) (lf 7527172394363048755240) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 1157536164304470028) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748884) (lf 639588117598289932) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14295670941) (lf 8855139796094808195088) (lf 1099005860212703302) (lf 14295670941)) (node (lf 16845873339) (lf 9150404811357684154414) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 141304022384662) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663447770) (lf 9076842996352382992396) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 17044242358287) (lf 7600878297068635340824) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 8043699252721969889338) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 107756837699617) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 9224317870850037137422) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 8560172040397571784730) (lf 40134926016521)) (node (lf 128104984289445) (lf 8855220868584682405918) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167947789) (lf 88521021857818) (lf 5167947789) (lf 5167947789)) (node (lf 8389238829) (lf 7453178234893030866952) (lf 8389238829) (lf 8389238829))) (node (node (lf 1216014783430656015) (lf 878296495538143256) (lf 9002893904764476096550) (lf 1216014783430656015)) (node (lf 1523892) (lf 9298239969427482083368) (lf 1523892) (lf 1523892)) (node (lf 119861130453186) (lf 738668406630522894) (lf 119861130453186) (lf 119861130453186)) (node (lf 13798732086666477846614) (lf 1107962482066112524) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 47832447049751) (lf 9371657637358869921808) (lf 9003056058540317540434) (lf 47832447049751)) (node (lf 12685107381) (lf 7896134300734210031662) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 945840589646340122) (lf 67626072629275) (lf 67626072629275)) (node (lf 8523833463) (lf 6051225688587089690638) (lf 8523833463) (lf 8523833463))) (node (node (lf 270365) (lf 7822131141761518780444) (lf 270365) (lf 270365)) (node (lf 117111747289221) (lf 9372026955618059157562) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 127550328717345) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 1125984577425457174) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261243017) (lf 3195245) (lf 9002956948562189631514) (lf 110512261243017)) (node (lf 368677) (lf 9371864810638310735902) (lf 368677) (lf 368677)) (node (lf 5302214727) (lf 141296371548168) (lf 5302214727) (lf 5302214727)) (node (lf 925745) (lf 7453232278088559411208) (lf 925745) (lf 925745))) (node (node (lf 7600842263877932630150) (lf 878304192522305566) (lf 9224317884044176670758) (lf 7600842263877932630150)) (node (lf 12685058213) (lf 8043618180232095678508) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771141) (lf 1157560353694859278) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950812216) (lf 7748371178268217606156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 9371864802941729341456) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 9150666020136072118318) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 882795691481792545) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 9002749776382260445198) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 8855211860285916020764) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 9372026963314640552008) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 1157552661676752978) (lf 1777873) (lf 1777873)) (node (lf 3424565) (lf 1107976775717404694) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 9224119724561060380708) (lf 42333143965709)) (node (lf 516143) (lf 7379481348182792060968) (lf 516143) (lf 516143)) (node (lf 5436448841) (lf 141296639590412) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415253) (lf 7748542312855034740744) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114908697059465) (lf 7526956208386795044880) (lf 9076743947946906239044) (lf 114908697059465)) (node (lf 8120639529) (lf 8855364991469339918380) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 10805100566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243696187) (lf 909804095509413900) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 981886983818403978) (lf 6420178589958019465240) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 8855337975369133785142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 882796790993436705) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 9076680867865308987406) (lf 3178765) (lf 3178765))) (node (node (lf 96218610196615) (lf 8855274910680699322396) (lf 96218610196615) (lf 96218610196615)) (node (lf 972891882211803272) (lf 9372081008709192351820) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15638241445) (lf 7231754255613330292744) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 1098989367538040854) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 11074117765) (lf 3424597) (lf 9224110711864247484442) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 7600833264370896437278) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8634058123378647646346) (lf 9372026971011221946454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 128108474212521) (lf 882780298318888968) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6346382602072256233604) (lf 878285499884830736) (lf 9002956954059747770404) (lf 6346382602072256233604)) (node (lf 11879702697) (lf 9371846801737359360040) (lf 11879702697) (lf 11879702697)) (node (lf 63228026200147) (lf 1157552656979132428) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135041811574325428) (lf 9002650696090946486284) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 116560313417880) (lf 6346391609265000529936) (lf 1126034055449444422) (lf 116560313417880)) (node (lf 138001528610971) (lf 8043618181331607306286) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 747686059164614682) (lf 16711885013) (lf 16711885013)) (node (lf 1144052309766652090) (lf 9224479999337111142412) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 52231030431767) (lf 7896125281440327368728) (lf 52231030431767) (lf 52231030431767)) (node (lf 1613893) (lf 8043708259921224646714) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 1157536168062566468) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 9076897040647423164430) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989886728962057) (lf 3539297) (lf 909811792090808346) (lf 1188989886728962057)) (node (lf 8560118009301034123428) (lf 7527091324072197799966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 141303619682337) (lf 112713566560397) (lf 112713566560397)) (node (lf 200119438377004) (lf 9076491713382424199176) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 113809185431691) (lf 963877532842246168) (lf 945847186716409894) (lf 113809185431691)) (node (lf 1387172460931514421) (lf 6862972516317008347180) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 64327672045637) (lf 882783596853862414) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775440055) (lf 7231817308207136849932) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10330573028833030774806) (lf 7527046280379342618640) (lf 9224471030620763357266) (lf 10330573028833030774806)) (node (lf 12685058221) (lf 9298086850338686091310) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 1044919782924886042) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186634616894) (lf 7453178238191565750286) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 9150296715071022415900) (lf 1319069) (lf 1319069)) (node (lf 8412634141899923931268) (lf 9150503904843137646664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729121) (lf 137447141326881) (lf 729121) (lf 729121)) (node (lf 3309863) (lf 909817289648668694) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7379454317793297612932) (lf 3162479) (lf 9076843004048964386842) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 9371873817837565493278) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 945844441561317384) (lf 5302181903) (lf 5302181903)) (node (lf 140753663295664) (lf 882780298453483528) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1187857) (lf 1144021519950659638) (lf 9224480013630762303526) (lf 1187857)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 84671052595222) (lf 16443416773) (lf 16443416773)) (node (lf 136905775456441) (lf 7231871351402665394188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 5829873772398985314328) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 9372062977818008420398) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 141298250596388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 747675608167006222) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 7379481341585722294300) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 8855365009061525962828) (lf 57730333745161) (lf 57730333745161)) (node (lf 1712289) (lf 1126015366369067090) (lf 1712289) (lf 1712289)) (node (lf 3522875) (lf 945863679390810134) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1207006484530069517) (lf 3424633) (lf 8560172045895129923620) (lf 1207006484530069517)) (node (lf 105015105872015) (lf 8855220874082240544808) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 738667307118895116) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 8560235080896750436360) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114910844559497) (lf 9371630615761105649680) (lf 9076897070334237114436) (lf 114910844559497)) (node (lf 12416639129) (lf 8855392013067104190508) (lf 12416639129) (lf 12416639129)) (node (lf 122060287959250) (lf 141300800765974) (lf 122060287959250) (lf 122060287959250)) (node (lf 13946306041455445950522) (lf 1107962482066505740) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 10478164998020239958042) (lf 6862963498122637312024) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564833) (lf 7896134305132256542774) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 141298384814118) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 1044913185855422478) (lf 3211535) (lf 3211535))) (node (node (lf 127004935774343) (lf 8043681221830785957916) (lf 127004935774343) (lf 127004935774343)) (node (lf 50033081294923) (lf 9150548944137946316878) (lf 50033081294923) (lf 50033081294923)) (node (lf 1099005867796758692) (lf 9224002615577585745928) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211591) (lf 1098993765584617494) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 13221798021) (lf 3539287) (lf 7748380193164053757978) (lf 13221798021)) (node (lf 101716168335525) (lf 9371720695450234617886) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448843) (lf 9298239996915272777818) (lf 5436448843) (lf 5436448843)) (node (lf 9150634525732254580904) (lf 1044909887320145928) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7527046286980775231620) (lf 878296495001272336) (lf 9224416962136467374116) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 8855364989270316662824) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1125988426924900364) (lf 6107619411) (lf 6107619411)) (node (lf 66528440377431) (lf 738667307118805004) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 3691192343) (lf 7379409277394614468624) (lf 9076743951245441122378) (lf 3691192343)) (node (lf 4094124077) (lf 9371783754641110941742) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1157532866709061658) (lf 16711884953) (lf 16711884953)) (node (lf 8389615677) (lf 882783596853772302) (lf 8389615677) (lf 8389615677))) (node (node (lf 105014032031887) (lf 6198817663272125448220) (lf 105014032031887) (lf 105014032031887)) (node (lf 178126521434181) (lf 8855392020763685584954) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587355) (lf 1157560357318737988) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 747682203089190934) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92919001325703) (lf 3260771) (lf 1107970178647900186) (lf 92919001325703)) (node (lf 163831125229612) (lf 7822257243650597011486) (lf 163831125229612) (lf 163831125229612)) (node (lf 990906280989769924) (lf 88519813021704) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523472943) (lf 738665110377365512) (lf 8523472943) (lf 8523472943))) (node (node (lf 113811198713999) (lf 963877533110681628) (lf 1125991174495584294) (lf 113811198713999)) (node (lf 16443187381) (lf 8855220876281263800364) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771155) (lf 88520216068110) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371723990) (lf 8559982881516640485388) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14563877001) (lf 9371720687753653223440) (lf 9224480056511715786868) (lf 14563877001)) (node (lf 16980091053) (lf 9298113871936450363438) (lf 16980091053) (lf 16980091053)) (node (lf 121510733373595) (lf 1107970178647597082) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099733975230) (lf 9076491716680959082510) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078370853) (lf 7600815248872875294748) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 9150512912042392404040) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 1157552661139882058) (lf 1827033) (lf 1827033)) (node (lf 3522857) (lf 1107975676205760534) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10403029131) (lf 3285391) (lf 9224480007033692536858) (lf 10403029131)) (node (lf 96768634421388) (lf 9298239963929923944478) (lf 96768634421388) (lf 96768634421388)) (node (lf 999913480378728590) (lf 1157559253780561928) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7852679251) (lf 9002893888271801679880) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361882121) (lf 1135039060579942512) (lf 1098986069003124804) (lf 44531361882121)) (node (lf 12819292327) (lf 7600977387255553949740) (lf 12819292327) (lf 12819292327)) (node (lf 48934106488855) (lf 141298250317846) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 9002758782482003574796) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603019) (lf 7379400274593406222360) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325167) (lf 7527172400960118521908) (lf 17114325167) (lf 17114325167)) (node (lf 9224362949183415074970) (lf 945846092506480676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 9002758783581515202574) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102788) (lf 8043564128240474112028) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107132035269) (lf 8855401037858544992332) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925349) (lf 1157562558757945448) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 111055641034774) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112709673787531) (lf 3187075) (lf 909817289648947236) (lf 112709673787531)) (node (lf 104465417232526) (lf 7379517376979811090472) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 1157516373094875148) (lf 16174948559) (lf 16174948559)) (node (lf 13724936103172250681396) (lf 9076897037348888281096) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 221207) (lf 6420169578360718196752) (lf 1044946171204288582) (lf 221207)) (node (lf 16711622837) (lf 9298140892434703007788) (lf 16711622837) (lf 16711622837)) (node (lf 135254830145746) (lf 141302814277654) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204713140411) (lf 9002920912068589207564) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 12684861595) (lf 8043555118842196099096) (lf 12684861595) (lf 12684861595)) (node (lf 1548449) (lf 9150666024534118629430) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 1157536166049300518) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 7748542316153569624078) (lf 3375377) (lf 3375377))) (node (node (lf 1035927981531660455) (lf 8043708243428550230044) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 181425459019851) (lf 9371927887421373104206) (lf 181425459019851) (lf 181425459019851)) (node (lf 135255501365414) (lf 6124958618387998687240) (lf 135255501365414) (lf 135255501365414)) (node (lf 3342663) (lf 1126027458379579414) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p41665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x302431d8c0296571d3c5608b2a965b1d4c3a7874d16b22d4c3148b2ca43f19742ed521d87160de413d4a8b87160e0400f801904c92a1e3a9875115162a1c3018a88a3f347e41e0517390521ff23acc75922e5486e1338246a43309ac1235217a2fa34f290ac0210199484e0f381c723af473c3d7518b80ba475a3e5c7530ea2462a3aec75d0f9548463e5839d0eba1fca907c3ff241b46ec123520ba3660f02904c75d0f71481e3dc83c5240b1d743ff520391021dda8ffc01103bd47f62288b3aa3f71d4c3a886190c360f1c10383c103ce47e63fe88290f6d469e1e383cd07a6367c6308013076d468e009800aa33f006c005518f872a0f341e98d9f22ba31825bfc7530ea2181c3048b7ea317181c3048c12a2bb004c8c24b3ba346176a3abc86f101519ae3a7874d231e1c3c8c7874f0e9a19ac8c591f923f61d5c38847ad8eba1eb23abc305167607948a08379071609ec3a983870eae17ac2f98dcf046e358c325820f14ed1d5e0f29141048e1f0c3ab87b10ea21d348ae91a70d812cee0f28379071609ec18285cb0b8615643a985d1233e13648fe85ef04da040c69e8d1f1a7612cc3258b3aa3fb07941bc838b04f647f41c0838b04ba09b456091ff2403093c6b351ff8ea61d348ff8ac2a33f17ac2f9810307020e2c12e838703ca08dc3a98d15233e34ea8ffcabf0c722ae42008abaa3f7462c2e585c30cd615641c9918f0bd147e68c785cb0b8619ac2ac91f90726462c2f451f9a31e19ac2e585c30ab20e4c8c591f90e9e1d3438883050bda17c48fd8ddb23fb197c8ad51fb8bea0e041c5825d03ca0de413d85ed070e0e2c0f285f5046e1d4c3a8864b04da2d3c53b8ac10c122ca41d28b22a3f307943a9838b070e0e042f485f50bda358c11b825d1b9e467e107824f0c9629aa8c5c66b231e07943a7874d07160de42ee8711060a09ec8c5826d22961f143ac883d231a374c8fc919f1b9d47e62fc915ca3df0e4c00c84370775462e8c7874f0e9a1c442ee8751231647ba8fbd1f3048147d612791f3839247c68e787c0a3df47b432f81031a7947b6182915aa3d7044400548139052204a8f4c5db107e204642f8810a3cf09b412151e58bb6478e3d888811075478610781c6a3bf09cc0f551dd9bc212cc6cf466ba31e1d3c3a6854f0cd61c428edc44f1b6947661e683c0a3af006400551d58036046a8e9c42923994746264868ea39f21fc3d2476f90fe1dba8e6d1bd07f9472e8aa880aa3931d443a784cd0d1d471e01e80faa38b039c010875b80ba033a335c66b060a14843ad51938d5a2d5a532c6a5180d1d6e3ad883d0eb21f148a5475b8bba29948df81e506f20e2c13d91930bf209b48a587c90eb620348e291471b62467c6d951c59b8236fc8cfc64b2335464e2ee8a65237e07941bc838b04f617748c9826d2296467c3e4844f16a946fe3a8874f05921a428d1c84116ab46641ff4a658bba07941bc838b04f609b48a587c50eb220f45aa919f0bf246745324b55a2961f243ad880d04da0e041c5825d03ca0de413d83fd15831d4c3a791a315812cfe41e917c8cd70de40f2838b04f60c141ca85210baa172c2f4866b0bde17b421f8b55237e0e041c5825d0ea61d3c59f8d5aa387108c8e0c3fd235a0e728dfd14b167a46ee3e49199905220325aac381071609743a9874f1aa62cfe13691988cd707941bc838b04f614848cb8b3f04da452c3e287c90eb21d6c41e880d233a2cf45aa85f10cd646ea8cecd5b041e36fa5aacd53041e366a59fc5210be617d4136914b0f8a1f243ac875b107a20343358dc11b3a2cf621183fc8cd71d443a7874d22fa2cf45aa85db233a19ac35f84a7167d2cf63a8874d237e176c8ce866f0d7e129c59e51bf8cd2176a8cdc7530ea21d3c8cd51bd901a176c3ad884094cb07941bc838b04f61d4c3a783870702097411b826d14ee29ec3158a64a377359c1078dda955b1d4c3a8874d15662ab431d8a78a343039c1f8518f8e9e1d34312918f23421c4a8dcc44f236f0ffc8dac3c5236745d440451b1884646be1fe83a1235b201c8d2c87f0fd146868d081e506f20e2c13d91a4a357017407380cea34b14848d282b0a353081c0f351a584da46943ab87b1234f0b540f551a58f86202412183fd23471d4c3a7862d0c5e2d428d0cd2d01fe33da8cfcdc50ea61d443a785d50b960e2c1c0917d1b821a3c34884c9087e0b246ad825d2333093c55c8ac1958218a455f518f8bbe0c141bc85e30e9a1d448b686c103ca0e2c13d8753231e09b48a591970f861f1410387570eb2186c3d8883d233a46640f5519d8ea61d443a78de11bba192c8cdc5db169e19a45a8519985ae45f4682519784da452c8cac7c30eae1ec40f351939b6645f46da519185ae07a28c7c5df231b1d443a7918b85961a428c4c00d0bce461e02e91858042002a8c1c05d0015460621183a0a2ff093c0e4517d8cb6176a8bdd14f048d45e62ed83c522ef20ec8bac8810fed45ce3e28244a2e3176c8ab8246a2df21bc3e2516d85aa0c148a9516b8cb645a63ac9167907a176a8b2c7570f6207aa8b1c25308522b828b0c4f70d7d457e316862f183d45766e98dd50cb6456e8a591598bb6455e3e2915590de20f28a9c26d22a3452c0f5914f8f86453644087b0a29709b4123514984da07aa8a3c44f07fd451617191438bfa1b028a0c26d1b05) (q (ReplayFast.packedGroup 6 0x1d3c5c287450baa172c369862910f62dd43b1880314720f745bd8397089128e63a688d713221a645b98029005a4b444a348d791ae1d343a98b810ea22e0c34c8b730c0614243a78b850e8a0e2c1c092ed25d604240838b5b13ca0ca417686d3147221d4132875f037a4a2a975c8d70e9a1d445c1874f25d62e12976c74d0ea62e043a78ac717094bae33b810916b54afe11881de958f18ac5634b7b80d61d343a98b810ea22e0c34c8b730c06142423a874505e21b4c43b8761147206c43c189e50116251c14980e4947301ac3a6875317021d445c1869916e6180c284874f170a28e43148947011e2dd246bc74d0ea62e043a88b830d322dcc301874f170a235c5bd8675257e0074971c3b924b617c46ed52bf8e9e1d345c2875117062dec3a98b810d322dcc30188d70baa17442e583870c522dd421f844900c201ac3158ac7011e024c04a894713ca4afc17782f1150a2644005803f24851a663a6875317021d3c5c2869925b549563a8874f0be21a3a34cc74d0ea62e0434c8a8524aa00a43a78b850ba20e1c3158ac725a2251c01592eca5c317ac3a8874f0d1d4b7600a800a8d33495401485d50ba21a641f74a398e9e1d345c2832d0ae61d4c5c08479052606cc3a88b830e8a0e3451c52bf8e9e1d345c2832d0ae61d4c5c08479052606cc3a88b830e8a0e3433a850714731b4c43a88770ebe1d843ca8783105e05e407085bb0286064c051929314711a663a6874f170a4bbc3a88b830e8a0e5c1d18b7b0cea141c2b686990c021b4c43a875f102a12ea34cc74f0e9a2e141d18b7b0ea22e0c33a83a50ea62e0492a80290c562b1c1c583870476073434c864b1bb549563a6875117061d4c5c0874f170a17542e8838b070e4b743008605150a49541f9823b0c5618a42fa8ac716ea07341d18b5b0d3219dc62f52558e9a1d4c5c0874f170a4b6c3a6875317021d445c192dd0c0a2a140268947009e2644023804325c64b8446b85d50b960e341c092eb089211141d183a524aa4afc563806d13ca062c978c067001549563a7874d170a1d445c18b7b0cea1d4c5c0838b0702326c315869924aa2b1a975c74d0ea62e0423c87511706142c0d888d700d603943c087830f0a1d7c3b087630f2a1e3c3f088310272065c4f280830015065e3a7874d170a1d142e1838d06f215cc19685bb02f20dbc0cb8143034a28e296ec74d0ea62e043a78b850baa172c3158629158e2dd497792eb25ba1124035808f012a251c4f281b3052615cc19692d90f021d7c3ca817aa5df1d343a88b830ba20e1c17892e325db490c4c852eb8e9a1d445c18b7b0e9e2e1433a92eb18ba317c2f5868ea5d71d343a88b8316f6141c3a78b850cea1d14369887b0ec61ef443b87610f061d4c5c0862916ea18ac56385d50b960e2c1c092e125b2112413283a507ce06f46ed821b0d32073454252d980d6023c4a381b325b14ba61e192e7873e4b968d287f4a5c70bbc1788a85009e2642970c29105262a140268946a5bf17441c39242a5bb1d343a98b810e9e2e141d192db8c522dd296cc47901c94b5e43a92d591162222969d15904894b462ea838d0716023c07e52cf8cea141c2b686d3259b12e492f8874a5974b1c1d052c98eaa1e940e452c78fe61eb40e452c5a3ae07a2961c7ab0fe320a43f852c1814609fa95fc74d0ea22e0c3a98b810c062dcc3028a85009e495c08c52bd8086011c00552bb99fe13b46d852b98bbe46fa95bc88d0ec21f3c15b52b5829e1bac6a452b3858e078a958c57302f54abe1ce92ad8bb61fa443f8838a5570c6415852a98cc2176a953c44f1b714a962f991bea547018c0b852a1863205a294fc05f0015470621291c08ed721fc3b5529d8e9e1d3438785530cd548163dc920507854a6e031800aa53315ec0af818aa52f0d540b181a6a503120c9405267a4ce05ea94ac5c308c94a4e1bc85c3034d4a460ae800aa51f17b41dd528d80be026a930c5bb24c212ea2b1c7470ac61bc4448c5bb0e6e2244415528b8f9a0ae2944c1b706660d441c752878bde0782942c29504c14a061d183eea4f30e4423e859d250249e42ec84010a2a0eea642cc83190a0e3a941c5c30b8a0e3a32cc7530cb14a062ba8577077549fe200845ea4fb1f741b751578bb6455c121527b8c96191293cc47d08bd49de0338462a4eb08d411d85fb040949ce1c883b8a4e31e6c18587650fa949be31385e8a4db017c04b526b8ece20da934c76110ed499e2dd8795111620b2932c7050ab9498e0db8585012a062a930c82d24bf222c40a48338eca20cc2dd48919126224292ec51b0db5354e6a98d51071d496e2f683b8a4b30c5416f82b0a4af0a7419b9255839a096a929cd6b1ada0e3a928c1b9248617441c7524f82f60ae43cb88790f9d493619b829d071d492e2fa843e834706d40d15235872248d2924c5192485491e1638112a3770fec8dd8244a48b06e428e8140a48706e40a0524186a60c6a91fc1b506aa068a3bbc777110220228f1c5db23c6079a91ec0b10ef21fe291cc32d247148ee05887b30ef321bc3bc47d391261f4a91cc7490ae60dbc0bd87dd246f222c3ca5235899612b2919c86f110548c62dd8821112620aa917c2c705963b42916c5f30bd148ae3e0884d90fe2132914d1bb07f9489e3e08755109a18da912c755109a18c2911c2d303c548863a9874f0e9a) (ReplayFast.packedGroup 6 0x1d4c2e18379071a06a4530874f18521d4461385d50ba216442cb85931842301460b84f708be129c2a88401181e495433a8d3d032633321a5c74d0ea617541c5838d01f6254c2e885c308da11dc2398c05179e253c22f843707dd0a3e3a7874d0ea630a43a88c270cea19dc607810916d9085e1c5838707020de4928800d00d61d4c3a6874f185223843a88c27042e002c01f804125ee00e40108ab10c462a5c530895305de30d467f8ccb051e06540c792391a7605f450443498ab61b7c3914217871a1d3c3a687531852170c1bc805d0352298410b828b9412020c0408c49129d085e0d6805d005201ac3a7874d0ea630a43a88c270e8a0e2c1bc8573065a05ec3ca875f0f761f743c08b07261e2ac4177828b06de0d2c1a4834516a6023c5d7827903ca0aa410b81bf16d94c3e3a68753009e01245e78953051a4c3a3c0c74f0e9a1d4c6148573035a01ac0bd87950ebe1e0402e802907160e041bc807d010a254c4a7847301ca0a241478b53156209e4110825ca61f1d4c3a68477035e1e042e8838701ca00a4016930da486266a985c5d50b961e540bd806b08914c266d98d050ea61d342e885c31ba613dc2738c16a60f0bc4367813b10fa20d43c85305a5fe4c041e6930384da3612980c26d1aed4bfe1368d70a5fb01945b952fb9b62113c6df524f964e2ce41de8b4688e31d4c3a8874d184e301c31e8b5682f70cb40bd44698ea61d3423884691809235e92788d71b260f4c6cd52f98c32010c30d52b9858e046254bc7530e9a2a5c30192b8952f1d4c3a68a97179d1e1625881148ec71d8c3c252f78ba2170c1c6838706f2490c01081a88f3f224c3cf40b7816e002a3aac7a50eaa20e641c85daa5eb00741dd528f803a4a3a979c13b147205ea436c88110d94bbe02f9292a5d71d443a782cb2562253c4c891caa56317cc348524f91ae0f5492751cb8ea61d3c3a691cb256230a296dc0152587018400541c183824b0c1cf52d181fa254a95cc60915614a2e2f981e0a4ab001c57492d125b64a2c9709255129e0e2c1c392eb047608e40fb92b924594bb66cf84231b894bae2ea85d107e618a49114a978c0a2a5a970c7510e9e041c0828692a5b7310494552558e9e1d343a88c2b0ea630a42ea85d107de310492a8bd2a5a3008c96885dd0ea21d3c3a685d10b860e1c1bc82cb055a1a4c17284cd22c14b46968928aa5b31d443a7874d18561a9460d52d18ea21d3c348810f0d1d4ac63168b08a517000494582cb02354a2e00087510e9a17442e1838706f213341658113251613dc4cc85dd0d7e0b9415651cb8ea61d348e5528b87160e1c1c083790046494292ac60311ae366c927c3cf1b61488e3a987510c461d34613899b15622f3c304803118b9472e3148c498c5e2c1a620c5eb0ea21d3c970810f0d212fbe3a987510baa17441c58387046a0fbc2fd861895d3135c92a494f929e1d343a98be90e9e2fbc315899115d12fb633b8329056e1b4c3e6888b10e92f761f383b697770e845b0d2c3038d1e263a987510bf608ac30d47678ece1e2254ec00d001527ee8bb85da929f0b1c3a8874d17da1d4c5f4894f153a18145c080170e9e2fbc5b081e10cee17cc2f78dda929f06f43a6875117da1d3c5f7875317d21d144a78bbb0a12180c3158ae9039a2d8433b832905da1b4c945887493331d443a78690929f1d343a78bef0ea62fa4624874d13f6013c4cc804d129e1d445f6874f17de19dc8e549fb9702005c3a6875117da1d3c5f789fb0cee19d45b08bdd039a043c527c5d5071a0e2c050809f00ba03ea4fdcb81002e01ac0de87510e9a2fb43a78bef0baa0e341c58a4f129e03ec02e8c4113f6027c2b9832d039a2d8417681af249d31065c0874d0e9e2fbc3a98be901163102623c5f32445293e3a6874f17de1d4c5f48c470ea61d345f48479052606cc5c0806b037a1d445f6874f17de1d145b0832905da472c4cc82b90f9a1f3c3af87610f021f743cb80e106de293c95889fa949f028c3a8874f0e9a0e340be810725261a4c52781911a794a2e3af928aa3971d443a68bed0a160bb43a78bef06521d4c5f48479052606cc5c0806b037a1d142e1838d06f20ae43e6875f0f021e343ee80e1026e0dbc05181950352293a627c5d50ba2010c1f84c4996c2311e0e68c418c562ba25c1c5ef0ea61d442fd82230c352e061c0838b0e9a1d4c5f4874f17de18ac1308ae896f7176c8e583fa96eb018c5b9c02500152d6e1ce8ac7a5860712542c0e5027304e43c14a398f2a222c3c649e587160e044f281d5001a09924f2c38b0702002c4c881cd00aa01f4130499187160e0412e49478bf217ec6308c4705ae3102311c6230bba188246bcc4f18920f3462e480390ca200a3f0c01700151a6600f8013047511d61c58387046e08e40cbc0112309023e3a9874f0e9a2e145c08ac70e9a1d4c5c0874f170a023c96d41398ec21e3c09d408f8e9a1d445c188d713220bc40d8869916e614243a98b8108ea28e4542806b012a023c4f2894705264b643c087830f0a1d7c3b087630f2a1e3c3f08831032e04e2542ca390e9a1d445c1874f170a2dd433b8b5b11ae2644178875317021a645b986030a1211d42ea85cb07160e042248265072e06f40e683dd150a2014148821b0f7f1d9c3df4b758e9a1d445c188d713220bc43a98b810d322dcc301850908ea))) (q (ReplayFast.packedGroup 6 0xde41c681a90ea61d443a685d125ee00944cd84f70d7e11a21a4c5c306f20e3406f806702e605ac0d4807d0ea61d3447085d50b96105c20c8449018e065600e800a81bf01f43a9874d0b860e341bc81a514c2065461081490b2231d41a4899b0e9a1d443a98c2705e2142c3a78c29065a15cc0d7807d0e8a17541c6838b02ee1e543af878d105a04ec2dd802901be4b421a4c74d0ea60de42e1838d034a29840a4807d0baa172c1478d3d25d62ba422441958e9e1d343a98c29065a15cc0d7807d0baa172c43b819513360a3c0bb8d3d0f364bac3b2888f069211220cac1370e9a1d4c1bc85c3071a069408e8a6082471d343a983790b8604dc1c681a514c21d3c6148751184e1d142e885cb0a160bc40928123182e023c25384f90ab61a6c36f8a850cee0652542c32d0ae61c8c96b86ce949f0e041c5825b0ae121de07f813686930cb42b987450b96170c33385f10f220d2209bc07d18de1d343a9807d07020e2c09b8265160e095466f48658bea0ee23ddc5d50b960e2c1c080670f1f09842cbc4450ae104de0de81370ebe1f343a7874d0ea630a41968751184e085c1638b6c88e7019400542178cee0bb415c417b8e9a1d4c2ea838b071a01f407e8953102a1e543a78c290ae606bc3a88c270b9619d4283817b097601bc1cb8449170104de3a68753035e1d44613878d042e266c28582f1026d085e3a68753042e2db414782cb1a090a2e60b86a5011d085e3a7874d0ea630a43a88c270cee0acc03e85d50b96341434992eb0323135c224407d8ea61d3410b874f185201f400a819111c2002c145817302250d9e69d86cb1a890d2e3a8874d22890a3617186c080fb01f400a81910e9a1d443a98c27042e266c178850b036201ac3a78c2911c20b1c3ef800b00ba0d2c09d878d0f1e1d7c3b087950f0605ec504808100f6020c5838953129e0a3423980e486971d4c3a685d5071a0e2c1c38029047603ec558802b12a501f600a807d03221d343a88753184e085c4cd82f10a1601ac3a78c2911c217542e5860117060b2c3ef800b00be01841b38c0f021e0d2c50485ed065a264421f88770052293a1b3c74f0e9a1d4c6148751184e1d142e585c30cea4b3c69e8dc1091e14ac2ac8c20869701f43c4874d0ea617541c5838d002a064447082cb0016017407d895300c21f7c1b38a610ea2309c10b899b0a1606c4035874f18521d142e1834b08be30142cb80a70b76333441686750ebe1eec60747bd90ca1ef243bc1b125e51f7e3a7874d0ea630a42b9856d1412043c60747918ea21d3c8e845b390f21e3a1b3c1910ea61d3447092dd071a0174977407d83221d4c3a688e1002a002c3a9874d071a0e2c1bc805d00be0d9c13c929316a62984052895300fe01f42b8d1cb129d0d9e3a7874d0ea630a42e585c307020de402e805f00c232d4335831b0aba33445d786eb18410ca613c8b52832b0aa45b641918e9a1d443a98c27042e266c178850b00d61d3c61488e1070206441b3832d06520cac5048b6d160e05f408792630116253c4a984730f2200a4016802b179e2ac462781cd251e185c5f741918e9a1d443a98c27042e266c178850b00d61d3c6148745071a06442d985730ada15c45048c0f129e05f40878095011a2db458389530cee0a343ee929314c2065436986010f2200b40158bcf189e2ac23c8c1b1150906560d8887710fa1d843b287830fbe1e44070836f032a04da3eec74f0e9a1d4c6148751184e043c5b68677133617440108025250211b45e78c41005a317a0c8c74d0ea21d4c613821713360bc4285874503220084012846d0c022fb436886d30d36199c23487dc97db1d343a88753184e085c4cd82f10a1606c4035874f18521d142e885c3071a0de443a887d0ebe1d943ca879102f604dc504817d034a29840928c1709ee123c9678bed0f03303c0878b6c88db17542e8838b070e08e41f8922288d31d4c3a685d10b860e1c1bc84fd05ca305c093808e83231d343a88753184e085c4cd850b036201ac3a285d50ba2172c2e1838d06f206a4530846d03221e040928c1708be13dc6028889186a129c2658c21087e253c1fb8469198a499c8e580a71412022c4a94c358002085c3a7874d0ea630a43a88c27181e045433a817d1a7a063c66648898baa172c97591c90be210fa3c0c74d0ea21d4c613821713360bc428581b100d61d3c61487450b96170c67b81370fba1e34333875f0f2a22240bd872314121b7c0be855d19b214bc61041918e9a1d4c2e18379071a06a45308751184e085c4cd82f10a1606c43a78c290e8a30d421b8781182e049465381370f1a1e3c3af876126161f7c504817d012a023466c8b0712a60644146836e8f031d343a985c30ea2309c10b899b05e2142c3a285d109ee13f4247869b0f02199c26686cf259a303a40cc76510311e062e1874d0ea60de41c681a914c200142ea8781252a1d3c3a68753185223841c58379180a1064312827f16a602ac666871b19a130d63a687530b860de41c681a914c2001410b899b11c249543ee8125182e30d43c08412986b175494a47dd8e9a1d443a98c27042e266c178850b036201ac3a78c291a0a04dc33a86770f1a303c5b6875f0f77043c3ca817b14111e063a687530b860de41c681a914c21d3c6148751184e174427b84a70aa2303c33a8d3d199a063c682446d8e9a) (q (ReplayFast.packedGroup 6 0x2f4c55a92bd07e11da609c874f0e9a238c00e800b0f021d3c3a6838d0baa17441c583870042009462e83f1047205045e98ab500622672148c00b00420fc209cc78101461d3c3a68751185601f41c685d50ba2172c1c0805d00c6062c50581af0ed2180c3028bd3156a0fc402680290522013c4aa899d08f20bc4285813901c51da63a7874d0b961e0402e8381071a018c0c580030716325c3b484cb02360b1c3ee8d648ed31e040328dbf00c634ec3a7874d0b96170c6e785590ed11f7e22283b48fbb096c1268b088f9f2b1c1cf47cd802a04623ddcccd19961b2c667479b83da09e23c0c38b06f217542e1846504fe1e023cbc44f19811e5621b806101310a4603e874f0e9a0a441498ab5009a25523c0c74f0e9a30243c0807c8f0f20d43c34791871a17541c591c681c30a4c23c80e08f1b1d443a685f90d7d1e0631e8b588ed314ac61141278d86049a3b2c00f00151d862f5875f8bf217a2369c5d50b86118a30ac24f1ac916be02f92dc8b2f172c224458b8be21e42093c74f0e9a4b640938c1a89f320d43cd4127824e342a236c3af089106460c88a0713e605544dd41918322291c0a48ba888d3192c69d43f385960aba1dcc63d17390d260aa8d48865318f4561428b80fa1d443a68bb10c0a2a320c8c14f028e29720bdc5f10bd1048e3a6812313c504de184824482471d3c3a68b59169a4ad458f4111829e352206fc0df122601cc49f40df80de01c44e9407d870201f42e5838d0e9a1d4c06f8a09026e4bac088800f031623842ea81230016019c22241238e9a1d443a98c2701be2824091813725c2266c0d8811100521d1428593070d3617442e1838706f2008c17284fd051504de088812300fa0e343a687530baa170c1c58379026e008401180f9199a06a44a98a61014a0ca209bc38100fa172c1c6874d0ea6037c5048111001e062c47087bb00150446091807d022204dc64d4111822201f42e5874f0ea217540bd81910d2505ee3a9874d00fa172c06f8a09021e303c3ef817b0ea2309c970899b05e2142c088812311c21d142ea85d108920e5c2f884bb077220541f8875f0c0221d4369417b8ea21d3c085810d0d2504de088874d0ea617541c5838d00fa03f44a981230b96317c06c8ccd026e007422441378e9a1d4c2ea838b071a01f407e89530246317c2e5838101be28240c5806325be266c0158ab1022223841c3800b004a1f7495c823482231d343a985d507160e3403e80fd12a6048c2e8838725d6317c0888ab100564c32091c74d0ea6037c504874f18521d4461386750cee1e02088c74d0ea601f42b8874f18521d44613925716da19dc03e83810e9a1d4c9758c9b129e23841c58265085e006c0e78d9d0776132c98440df80fa1d3c3a6875318521d4461385d5071a0e2c1c3838106f2044407e925112a6266c06f894f00de30f40158ab125d6326c33b8b6d24ae472a06fc5d500fa037c2e5844482231d3c3a6875318520cb42b98751184e00a409b8c0f024605ec4cd850b02210a3e008800a842f34b42148c7482f7048c06f874f0e9a1d4c614832d0ae606bc03e8751184e17542e5838b070204245b681770f2e1d843e78217037a09942cb412381be01f43a9874d0baa172c2e1838d06f2050c0d28a61028e05245d78c210ab2048c4cd828f1112132c64d8d9d1b821104212894e826f037c3a7874d0ea630a419685730ea2309c3a285cb0b860e341bc86750a0e04dc0a181a514c20524610855d0ab21b7c2478723027722343b08817097104de3a687510ea6309c283874f185219d406f832d0ae606bc03e85d50b9605dc3cb8761102e12ec1cb8441129e4bac2178c9a822306bc178813b147205da06fc74d0ea21d4c6138137181e141c3a78c290cea044406f806702860cb42b981af02e623843a2800f02ee002c08a8795007e01043af8ab1152e21d417786d2826f044406f87530e9a0d24610855100ce04dc03e85d50ba2172c0bd84d908924baa0bdc7530e9a23842e885c3071a0de4009800b004206a427b8a61182e04944cd828f09ae4c22088c7530e9a037c0a1817b0222303a0bdc74d0ea21d4c613838b06f20e041c3925113360bc428585d5071a01f407e89530e9e30a41968573035e1d142e8867502f605dc3af87970f1a21d43b0813b0da6205c016860109762f3c1cb83f282231d343a9838b06f20e041c3813724a2266c2ea838d00fa03f44a980df069230842a8806711c217442e18111001611b427c802b1562313c30a84f708d2305c0928a6089f31d343a985d507160e3403e80fd12a6174461e806f25022e02236c74d0ea60e2c1bc8381070e49444cd85d5071a01f407e846d12a504463a6875307160de41c08387026e49444cd85d5071a01f407e895301be0d246108551022211b65e7802d0202316a1d5c7e9074104463a8874f0baa17442e583ab07e6136408885eb0d210d2606f80670e9e1d343a98c29065a05cc4708751184e1d142e885c3071a0e2c1c3838106f214841a485af0b1a16442c58c0514c2305c0d480c709fa1a6c0b7800b0696003c928899b08da0bc430085f90da21b0443a82a90ebe2db43e68677056d0d2629080df00ce05cc0b5814307ea04dc3a7874d0ea630a41968573035e01f447085d50b9605dc3c98769104214c424783490bc611a4005801b003a112452744698b86) (ReplayFast.packedGroup 6 0x15c62b88271157e2514589cb330c562cda4a2c639128a029c5174abf957e18e455d43b986920e041bc831b0716085c051827f0ed234b43698dc900d209c41dc83091582020c5894349842e028c1c5838106922f3c369434998120e041bc831b071a085c0519293071609fc3a785cb181e01840c58c170246044452b8b3716620d2458a411182461d4c08886391691305e1388216981f0e041bc831b0716085c051827f0ed201a404083b89813172c2e1838b070215745e7c06104c12e161298c7e8ed3085c051874f0e9a0e2c1bc83f5170a09fc5e7805f14721da46078c1704e22a3459c8b370dc62cc25e9cc0907f51da610b80a307162f3c02f8a3906f20fd413f8b850e9e059c6078769182e306c5468bd3184308f43728b3698371d4c577863b1575305e22a8216981f2f3c5b6c05f16d9302640688290f9230161388242979f085c5c285e30e9e1d345e787110e1e2fb61828be38a422f7622a83ff101a20a43e48bd584e2091a5e7c38b01460de413f838106362f3c22a8bd384e22c525e7c3f50b96170c2ae838d01464a4c3a7874d04e2115452b8b39166e2cc41a4c6e506912ec62ea8bce842f2ec403285d5042e2f3e2e1845c9763085c5c285e30e9e1d341c5838106f233140308067080a10346348cad0e1e0984668831b0ae2094c1848acf0dc62b4a5c2c5d50b860fd422e4ab58c562e4a3ddd2171a89085e2f187530ea21d3c3a682170f7601740318065191e2e141298ab50cd61c446bf83050bf617f41228dbf1b8a1f14325886f00fa2c0c5d7c83d0d3a176a5c2c06500c601742f185dd0e9e1d341c583810492096c55a866b0e2235fc18285fd048a46fc6e287c522d6370255ac06500c634b42e58381071a01740c5874d0b860e2c1bc831b0aba37241dc827b01822ad21dccd2d1b920c242e585c30aba1d3c1dc872f1b8a17f46bf826d17032c5c3718b1c87731d3403e83b902451eee10b85e30ea61d3c3a6838d0baa172c1c5838106f209fc662806100ce03e4634818b0f76094c5c08b850e1e10242b889d315c52e16656874d07020de4668831b06122adc56a863f15992e063a9874d01be2b0431f863b15dd1eee1c0806107160982194c3cd0739085e2f187530e9e1d342ea85cb07ea2e143dd805d088a085c388870f060a1484194894f07fa203441487c9048e18fc563c63b17ad0ca61948267241e113c542c42919150ca61fa83290ed22b0431f862f2441293e11081de86531d4c12287c9105220341ff83290c7218fc55f43298e9a0ca403e42178b960e041c6805d00c6062c2ea83f5088a170c1c583790636157410b894f158e293c088863f04f603042fe8a84949f1d3c2ea83f50b9611144a78a4f15192b1e4a7875317c218e45ea421787ea172c2e1855d0ea61d345638217061214bc5cb8ba50c722ea2542c3f50b960e043b485d5088a1d3c2e18379063615745428b81174e2ebc37186f117252ebe3a9874f17c218ac5f14ba795961bc45704b8187ea172c2e1855d0baa11146508d4922c6094c565815514292a161fa85cb0b8615743a9874f158e2a1410b83090a5e2e943158ba6950b0fd42e585c30aba1d3c12187c510de20f456783f7150a14bc5744acf959e1b9457f4ac7885232823ddc753170a1d44563805f170219ac65a85fb0bfa332c660864b089e300457787bb049e4a946594b81970a0fd41bc8ac700be32b42e585c307022e02563c3f5158d2e162ee87530ea20e2c1c08b6d00ba017c12e8b850cd632d42fd85fd237e332c66087bb0c96113c6004b8596da017402f8cad07ea172c2e1838106f22e0618d855d19a21e5c184852f172d2db61c5838104c12d4e9148244961f0fd42e585c30aba0ff41fd811182222c2631f863d00f904463a981230c722c644f086f102212c1e2c58de295d335246a2852922fa34d42c58d3c928325044a680ab12412b1e2ea85cb088a170c6348cc50852118c660844f13e52ad60c885fd15631cbc6e24a8d994217542e58445085227ca52bc7530e9a295c529863b14552a162978c750e9e17542e584411a3e10944a78a4f8dc62f6a51cc5e30e9e1d3438881670e1d282e16391d494132f8c5f0862b15c1281e2ed9177078127ce4a787530e9e2f5c4e9c63915be18ac5ed499d9642016e5e0863b1779016602d800100b1266e14f80f892ab19141fd8953a33221824a3c59f0e8524fe5879193168504f609e8118828300fc0a048e188f649fa446c4830aee1762444c48b01f121de14f826090eb004c2f68bdc902f16f42e08444902b143c2d1847d0bb11f7600785cd0b7a0d540d281a902c646123c0c01b250d165e1ca84cd0959049e09387810ea61d443a7874d0baa17441c5838706f2165c010802507de2f4c46b8623046a09ec2f78b590c324bfc98085f9079e0b944a38b848b2f165c00a878100ba1d3c3a688e30015165e1c583810b2e09842b8478f84da35fa2cbc5d50b2e049e3c0801d024e017403287698baa172c1c583810f1d049e3a7874d11c6049c0054139a40a07a2093c38d070e1e042e880210282009409c85ed0ea61d442e1838b06f2049c17285f90c361e3411a84f7058e132c08c41278e9a1d3c1c683870f0217440108141133a04e43a88b85024e1d443a685d10b8613f42fc86c082731d3c3a687511856238c03e85d50ba204e43b486030c0a)))) (q (q (ReplayFast.packedGroup 6 0xe2c13d85710bf2377c69d93031b0a36c4184824715022c7c58c87c305aa18e444086c30fee2c3a2b8c37907020c6c1c3857096ff01f40938629129d2dc63a9874d162a2dbe58f863916312cc60808ce6907f20fc2ed4ab39a162a460808dd494ff1d4c3a88a7f16fe2dbc3028b70950719848b84a819bbe34ec184915094ff1d4c3a88a811506180c53f4367a3ca07a20cbc367198a37240cb85fb0bfa36fc5cb8dc488e309041dcc3050561065e08885e50ea61d441c5837904f635fc13683b90bf236fc23a8ae9032e29bc53b860314f10ee66bf826d07160de413d8dc50ba2170c1c3837909fa0b9449f4367822217942ea85c307160de41b385f90bfa09ec22e83b9152211d45748ba915424bec2278d7708e20c1412387c311021ec40f581e705aa083c15682c71aad11c63a9874f08e218e458c86e516a12a863a7874d16722cdc37286e3241d2a462fc85fd077204442f287530ea24c0c23a8ae916122e3451cc63b153e30043048bbc90b32a7c550860315211f163a8874d152e2aca369c26d1b190ee61c5837904f61d4c6658cb5198209b4227864b16650d9e1b386d3147217ec5d88b3107722f040fd82b1060a091c3e2886f107a4aa442c4bcf8e5e191a42cc2470f86220442c8ddf254e49ea5e0cbb10bf61d342e885c309fa24fc0fa8ae917521cbc59c847125f52ea66ef92a7164124fe3a8874d127d0ee659885fb1bba476c32583b896431d4c3a88b351666180c5904b318bf61d443a685d10b8613f45988ba915d22c243978c0700fa2fec5e08603257511c654b8470975304441338b310b86174427e802501aa17ec2f287531bba476c5748ba902ca12bc6ea864b0a522ff25d4d2210ea60ac40fa8b8d0c761b945cc4b8d8ea21d3454b8c069663170c2e884fd0ea61d346f28db9254e343c2768b0d97f618ec5fa4a3986ce1d443a685d50ba2170c1c5838706f209ec5c6845d09fa0b945d48a39127f24fc59886a30d422c32598c74d0ea224fc04786a5168d28e61c3837905ca170c2e884fd0e9e1d348ed8d0b16162ce459b8b2f0dc604bc51c8b3102ca28aa5d4c5c30ba213f43a68b8f260209b4584872f19ce13b45fd4ba79012191c5cdc88110b12e5e3978b938c9601f25c7c26d1b112e363a8874d0baa170c6c68de504da11746dc92a7166a2ce435186a1170f481c0f546d387160de466886d3199e09fc397807d171a09b465a85fb170d2e363a6879716712e1e3258cca9703180c5524b739bc237542c58d9e96db46fc6f14b49a3ca07aa596c8430bb520ee41d85da832f36fc08885e5233a08440cb8c52961f136c1e24aaf984a2abc3048bcc95d304442f285d50ba20fb48ae83f0956309248dd4a8d8de21bac0934a39870e0de42b847bb84921774129824f192e359400b81de8ed31bbc374812686cf0d9c091c5cb0b8615741c0837906361d3c3b48dc91a5a0c243dd8dbf14722e040914a3987160de413d81f10bfa2ac414547bb87160de42fd85f904f628e46e247698ed2172c2e1855d07020de418d85d508ba2a3412387bb0f8a21bc41e85db0e9a0e2c1bc866123b617f413d8b170dda2c7a546c38106f20c6c1c583091a4e113c1dc84690bf617e413d8d4514731cbc09147698ea21d342ea85d10b860e2c1bc845d254e0ee43258ddf0bf617e413d8de5166a2ce435084fd165d0ee63a9874f0c8a255460188590c5e22043e1824286cf0e041bc831b06ce172c2e1855d1b9234b41848b0917621eea1b3c5cb0b8615741c08379063617541b383b90ed22c2422e87ba928717942ee8019076d1eee3a7874d172e2e743718b9a8ed31d4c11e830904da34642fd8bb108d2349c2278aee87730d9c133838106f20c6c0888cd10ed209b40008d8d0bf617f45d892a7151a033c04483b886cf099c2e585c30aba0e041bc831b07160924130825d002e1da41b382450f921f14414886f101a20f43dd8b0f24c62ba23ddc94307fe14a4297826d1a6a0d2468c858b0bfa1eea4a1c74d07ee18fc5d443678ea61d443a7830904da4a9468c8d3d0bf617f438d836708d230923b4c1110bca33441368b731b1915c617282b08773172c2e1855d0e9e17542e8857107da1da44a18ae9077236fc6d28d97079a2b243178b8c877328e41dc4ae98e9e253c5c986e3171d28e63a983490a5e18b45d249438ba217541f68dc91bbe36e46d08423079a2e1a3b4c5cb0b86157411e8769061234b468f8423174e253a3b4c5d10baa0fb46e48ddf1b72368421183cd15ad15c608885e50bba17542e88019076e468404d43b9a37609143e487c5105221bc406883d07fe14bc57483498846347a10bc7f7078104462f187530e9e1d341c685d50b860e2c1c08379042e028c13f81110e221c3c94b834900c2103420480f904c215c21a4c111147219ac3a685e30e9e1c44182838b042e028c1bc827f0ed21d4c3a886d31afe09c42fd82471b7e36943e1845711022ccc59a87f70c060f02088c38b042e028c1bc827f0ed21d4c2ea85cb0222017c0338c8f0da609c41a48445165a094c55f434996da0442091c74d024e2d343758b1e8223085c05185d50b860d241dc84650b960e041c680610316028c1c585d501f20de418d827f0ea61d3c5a4840904e204440918abf1286276c58a8c2100da32825a4c38d01460e2c2ea80f906f24a4c13f87530e9e) (q (ReplayFast.packedGroup 6 0x360a3e5c7510f962a4a5a1c3c5166345d43e14b2588aa115c6d24b1b8e3636ca3f4c42323991f2e3a887e90f962e02549c7e9178a18145494b198eaa0722587c7a903892c363a9874f00fa307c3728ba495d30f143228ab3954a1fe2557c01f03bd20f632e871b0bb61be4919883c842f220410b499d8ea61d344ce4aad8e9e1d345fc8bfb0dc62fca554d1f903d52a9e40687f8954b21bc42d47a590fe1e940e24aa38cc21cbc441446d8baa172c2364a97a29a1faa37dc6610e5e1bea548d2ad07412a061e382070c4529fe2978b3a94ef14bc1ff48838df645a44414a758ea61d445e48c1d0c122aa2539c6650bb528e63a9875114ed072e10781ca901b21bc42d864690171ff45518db48ffb2a5c54046d3980e2cd431d8c00832f1d4c3a68b0d165d016e3a685e30e9e065c388805b0bfa0c643358cb50bf217f43fe874d0bc61d3c38883190cd634642fe86d28ffb1d342f1874f0e220c643358d771b0a1c3c2908305022217943a987510baa170c2a7845d1afe11d4574844f0f8a28e4907405b832e1ff42fd805b10151eee3a8874d00fa30643018bc683f72ddc3518bf680b717442e1805b09ea00942fd875115d2203454887bb03f607c43e28a7f0d5a29d23ddc7bb03ea29cc54b8aa39b5a13a46784a738f8a29cc31d87e8952f13942768cfa8fd31d4c3f447bb8bca04443dd4a918e9a178c3a78711063217ec6e781031a7520363a685e30e9e1c4418c8d4500b6040c6ea405b8e9a178c3a78711063217ec3878521060a17542e1854f08ba2ba402d880d04ce07ec0f88a890f8a29fc3549170951336fc97d920e901b0094406405b8baa170c3a685e30e9e1c3c2a7845d0a421c4418281110ea637146ee91db1b6a463c02d920e90171d342f1874f0e220c6438785d50b86333c6658465198232b44058cc50a9e040c664480b8e9a178c3a7870f0a421d4c3a8844f07fe202c325886f00fa2ebc60048738c722fda3fec7fd032d2036088838d0b860de458747fd8bc61d343a787110e1e148418283190cd634646c48d77101a1ff46bf480d889e0ffc405880d10de20a441e87c922fa09146c3824f254a35323fec54f0da7040c6c146bd863219aa147c7c50ea61d4414586e5150e2eac3048b8a85171d4c3a8874f155d065e0cb85d10b860a2c35e85fb0bfa1b4c16a81fb03ea13f4544828f15d21ff45488872950337542738d0a90e7170c2e884fd0e9a36c46ee8cff0cc21cbc276807d168e1ad431e887314db45cc1e247fd8b86174427e87531b72377c6f28d0f09da192c3f4caa30f962f0a147c5c30ba213f46688ccb199e3304653872f09da0a3a369c6bd0bfa17ec14581970da62ba43f481f10ffa2a245368a8115232a443e2872f1baa342c2738db48f8b1d443a6807d152e1f143038bd095230a3c3978ab2950333fc0808dce94eb1a8c55287cb178929b62fe85fb0ea61d446dc8ddf1bca29fc6ec84e5051e192c3518c128ffb17442e184fc8fd3179408880250f77002c156838b070e07f40e8800f24e91b4e35e85fd0516065c08885e50bc61d342ea85d10b860e2c1bc8cd104fe333c2328cc10e5e10642a88cc909ea139449f8b0917f51af61c5837904f60a2c0cb81110bca29b42fc8a8108ea2ba43f482d50d7a2a2453a86d30f761ff46bb8dad0cca2d223feca730ea61d3453e87fd08960ef49278639164529f667384e71b051ff60f587b70f7220a43ec87fd10c60f0432286030c0e2ab2539c7530ea229ca3ddc7530e9e1d346d88cff1b9e139c5a38b41168a18e437287ba94eb45041368b308fd317e457485e5022211d41c5837904f6178c3a987510e9a17442e186c305620ab426d830509ee154420c8417095a112c36987e914ea1eec53d8a91169d29ee302860716491eee6d883c50fee22043e187bb048129d63a7874d14fa29ec3718a748fd3112c08885e526020f143fa887f0fd22a9c00580c7021e05aa553c41b075e4bfc982839c8da71d4c3a886d31bbe192c53bcb4f14ee2a463048b22950304442f285e30baa170c23284190aa233240808ca694db0de41c382e507160de413d828b032e17442e18a6d09fa2a0449f8d0b15222a262f28551095d2a062e185d109fa17943a68b8f26022c24136872f19ce2dfc2768bfb080212bc080914094db17442e186d31bca13f449f428f8ea21d3403e8c190c0a2a9a145c38106f20c6c540828f0bfa2c7c5a1830914da1cbc14581f5056129b62fe83090ea61d446678a89056207ec0fa8b1b163218145364a898c021d4c3a882b103ea0a2c31d8bab151218245748b8a971b19946ea4b43972e3512539cb4314e618145a04b1f9a9215c607f8d0e851f2a04300838106f20c6c08885e50ea61d441c5838704f62c7c15882d5171a0a3c5408571163e0e041bc831b05620b545c685c3071a069435e85e50ea64c041368b9319ce18ec5d08a4309ce04946c1899509562e6608482ae971b0c243b48d19162309b45a4428f96362c64302860314da2c44021c2370472010c1474b6d96121d4c3a68b990c762e7258fc38b06f209ec1c0831b0bba0e1c6c686d305620b540f587b90f621f6444088430f86090c325824f23362db49294b0f834a0352540c38106f20c6c3a685d10b862a042fd85fd1bbe34ec6ee8db10e5e0c2427e8cff09da2e8a540c38106f20c6c3a987510e9a) (ReplayFast.packedGroup 6 0x4a3a5c9c51525012e3e0db9298971b0e4492d4b8b9612488207ec1bb01f903ee0dd80fa876f0e441db40f9837603e20c5c1b7031510561c98414835306d40d441a5836a069232bc7530cad19563a986548ca71d4c32943b587220ed21ddc391077512ae1ca84aa89530e5425443b387220eca256c395095910461c9841088330e4c20c44138726104a20bc393082d1cae3a7872a8dbb1d4436e47438e9a1d0a36dc7510db51b663a886d8834f06d40d347418e9a1d0239fc74d0e7d1cf63a6873c8e771d3439d47298e9e1ca2393c74f0e4d1c963a7872490eb0e4443a4b81867a498a5bcc7190e291f961b785bb24d61f923edc36f06161f4c3ed4b7780ba039c04d485b841e07a2233c4e50a5246da230c5db22aa216a141c4670b82118213ec27d06ea0a0a5b8c42307392dbe5c180430ea61d4430d878917dd2c6e2f58b1a96db063c515408f811e2c2449f4b49a2ea1e9a5a3c4231b252d163308b8c96731d540e24b2fa37a0ffc2908b15095f0e5425741fb87da004c1f8408f811e1d443a681fa96432c942278cc4962b136c8bc4abba5ca0f0a555d1b307fd29ee334867116d10eae43f83aa94f30f3453ad2e7078129c6972839c94cb0b541564a578e36376a4a2cdb51b622e5c6dc4859808617a23bec0d9015d1dee006929e8d471d3c3a68a748c43010c3a8874d0ba2170c8b045ff89660e7a1c6c3cd07350a0602187510e9a1b0435f82d509b62e1a0fbc0b10fb21df20fad23b03d50746414877a832f010c3a987510baa17441c58387046a0fbc310412389da0f12088c5d50ba20ea41f6405b96da2dc2021c123022217941c58387008617ec0fb81f500160ab40e8800f0475010e0cb805b014604442f285e30baa170c2328043164a2aac5858a788087016c13885c30baa028c232837907160a040cb8123022217942f183870bfe2c2c351838d0c02010c59046a38bc61d3c3a683190e2117fe02d82710b861754051846506f20e2c14085ff16262aea2ffc38106f2016c13885ff06360abc09181cd132117fe0cb85e30e9e1d34388870f253a2aac52b408f8ea21d342ff8a65011d17fe35086ad16f1048e09185c30baa016c05184650bf6178c3a7874d10b217fc388870f15560c142908b250f2209c454445ff824621641c5837900b6028c13f85c30baa11942fe85fb0e9a17fc51c8a7b1bba377c3978b388bff09c402d4123928a065c02d80a3022217942f1874f0e9a17542e1846502462c2c1c685530e1d0e362e185d500b6028c232874d07160de413c8271164a2ce43a78b370bfe17e41c686a28bff17fc6c246a39b8a2a846f2438d8b86175402d80a308ca0e1c1bc869b05ca1a8a091c05b04e2170c2ea80a308ca0e2c1bc82790e9e1d341c0812315560e3418d85f905620b5453c8b39166e2c5453886e51bc929e602d8a7908ae36e253cc38106f20c6c53c830908ae349a53cc27107160de405182790ea61d345b74a718e9e1d3459c8b37162a29e43728d8d170e36e2091c05b04e2065c2f1874f0e9a2c9409187110e1e4a7452bc3050a42483c6bf412380b609c40914945832e0e2c1bc805b014609e408885e50bc617542e1894508ca09c45978a70928b18041c5837900b6028c13c8271071921662fd81110bca17542e883ed07e21fde01191a28f631b2c35947918ea621643c886090c0a2ef23c8c7530ea230043038bbe8bff016c59281970bc64a743a8874d0bfe36c46ef8dbf0dc60ffc40488810fee1ec41e291df09b60b54361438d8b86175402d80a308ca0e349498791147229ec69d8b4514ad1e462e185d500b6028c232838d252604442f285d107da0fc4009800b0f2225145388a2b1a762d160c78cfe928b0e3402d80a325261d4c3a68457128a349c678818f14692d0610881e8965f2c94585c55108311a8e58587510e9a2ce43518b349557065c2f18a958e9e1d342a7870e90e3217c438488590be2212549c211027129c63a9875114e22cd43028b3294f31d443a68b390d422cd2421c2a90d211f2e421921e8d7b155433541978d7a17f4405838b0d7a0de402d80a304fe17442e185fd09ea175423281970f9607d45848457127e36d23e5c5c30bc617942ea805b01461af423281110ba217f427a838b06f209fc0cb8b25082a17ec53d87cb07e229e453ec023001529ee22b8db083f707ec5fd4a798baa17441d383ec94731d4451c48598ea61d4442c4a758aaa1c3a539c20723c529be5498d888f731d4453a46bd8ba2170c27b805b0d7a09c4051837907160a042e185d508ca17e42f187510e9e1d3436182d5165e29bc0f587b90f621f6444088430f8629e43888a7b08ae36e45398dac94f71d4c3a8874f0e9a2ccc59c8b35166e2c543728db91bbe180c5544a7980b60c1490c4a6f94fa35da35ec05b0146178c3a7874d0baa170c1c58379168236d46c48dd504f2119422b8a6f0d7a1c42537c74f00b609ac59b874d1672379433286e522b2486251cca3914f629e43018a6e94eb29d4555860315292d062e885c309ea016c05185e30bba1d3c3a685d507160de413c846504e224fc16a8b411526477c3dc87b10fb2220442187c32432090c1828711168a46fc58984571b72487c6d94b138ea61d3c5894b418b86175402d80a308ca2cbe3a9874d165e2d0431c8b46968b090c1278d6309ca355a549cd7709ca))) (q (ReplayFast.packedGroup 6 0x11547a3802524ea418a9abc26d04e23d1c012906298eb31d4833930f84da07ac8d18246a4cf499c4074893a6ae176c3f891670eae224c43f935907f60ff42278521261e41c29acd3570bb645cc8b38757112621fc211934f20e14d5e8b38aa50eae45bc43f93570486094c9ac935b87f618b43225357a2ce21143ab887f04e24d6c1fd923b089e094c9ab535b885209c42ed917322ce1d5c449887f26b62ea49a78ecaa6b74d3c7a35359889e11549abcf4717523b2a9aac05d25b9224e43f92b5112642029a9c24326a31d744314893889e47ec83a91670bb61d5c552917307f610a4767801911264254325864504e22ea47a5534f889e4d361ff934b8a4212bc9a4c4db249d4d1e86d844f02463f5a9a2d0b7089e048c7e453438962460220fc3e7083d4d0607f900aa67f402c99ec0ff1f694cee80480a181fe3eca04ec0a10006027299cc7150e220d744a3533781fe3c7a99ac0ff20514cce38b870f066a1caa998c0ff1fa54cbe0068056983307b460c532d86761caa995c2f90db14ca61ff93278a4212b2992c4c509594c8e807932181fe3ee2449c5ed112531d60128f4b210231d47dc531f8eb21ea298ec01308360ed2449c89307814c3e211930ea6371fc4987415582aa02c298cc4ed1f714c5e8b385db0eae1fc498ac3fd26271484987531189b60f0a987c4ad09620e82986c55309594c2e26384aca613132c25583b5095a166c1f284fca60f0ffc982c4db25cd200e401882ea5ff169425752f78a7215142ec52f58a1e12aa979c57f09594bbe26184aca5d7132425552e78a4212ba8ced1670bb61d5c3f8919ca5c712641d052e181d2025a96fc1011f394b664fd8122a5af176c2288a6ca5a3040c80452cf889e2dea966c31911154af6081900aa57711fc32b52b9803a0eda95ac87f1892176c8b9924f25314a568b3883b22de1d5c422886d048609141338305040a0b5435a872d0c7e18ec94a83fe99e3459c3ab8cf0a55345cc1e1529d82023c6a94cc1011f694a5e0808f20a52b148438987190c654a4e325860ea51f04047e95287844e0802940c16b036e06142ec527f8bd617a293bc1d10f9149d69148fb4a4d7192c41d85db22ce2e6c8cc916f108a190c1fe82470c621cb429083050e321c4a933c75d0485498e127925da2ce45bc8f3525b841a071292bc9fb249d149e0808fc488a709c48ab441f80262e321ecc52708a60ffa10ac427083e1f9441786cd1006182c306821507b1495612184e504e23d5c5d48ed9085248ea927c44f0789493622783bea4770fec31e863490ff093c8b3916f048a0c1443f523982023eca914c2d703d5488e1e384b1171948868a782428f470c2c0cd87a30fa9487e4fd83c2a42f12c41dd51fb88462dea8e8d2ad16e1472e28886d8a39304047d851c7872217b42f451bf8a5640628d6d1ad07f546f61278c22a36f459c13591b5a2de090a8d9c20d23c5468e18282d50561468618282aaa33b0e8424c83fca3374aac5d8831905aa1ad439687170e22150419d82cb0e55464e1358242a31f0f4c1e1518b840e077a8c2c01f0bea106c5e483b709620f1c33e517d87aa38b28bbc103205145ae11081daa2d31b2c340516388a246d41fd5155861e0aba18bd0dd2076108c29591cc86230c4418b4c2b89ca43748aa85db0fe246646154baf8bea2eba8b0c48701f50c5e18b838ea2ab10a42118ef317f643728a2c51f023145060808fa89a6b0c141224d1f843a080268cc43d0775342e15981da99f70d6c0d44cf1893e0ffa659c42309660e6a656c0d900ed329e1278c3c98eb11440914c6f85661a52634c521111531761e783c298b70b2c5d84c4989ca13a47da4c418202386261ec213038930d616a92aa98572f0c1d04c29840e0712613c1032021308e1228c21839221a6182886898370cfc3954c19840a080c13382070486305e8f881c4981f1eac3e48bfc98131fb44228636980f1d745fec1c50486081c133820097f7017c00c8bf98722002a0bdc39102f52fde365883b10da1aca5f9c1011f3d2fbe16382ac8ca31944125863497a304047e64bc98bea0eea5e3c305048d2f161648bb0978712441fe4bc184a610a431b467d8d9619f4314860a977f040c8034bb186320aba5d7c01f03c52c2e22883c323660fea449c3fb078e106c1db488b80be05f40b7488188520fea43fc2af10f30acc58c486f85e60b92434c2b3055d219e15981c890bf14ac5aa485188a20f1241ac17d002a046a2b1c3470ac51f7e1c887de90530e44971482580c649da3f3c04323f50c060338b0a82830c040a0413d801e04f23a4c2fb24991b463a586d082f306bc0bc4177835e05da39bc7470e6d1b3e3a586ce81cb06cc0724135836204d2391c7490e451f5e3f387d68f3b1f9c3ce47d9906a20923d1c8350f451dd63ec87748ee720a43b9481d90f22072411c88b104520864498820908f217c434484590de21423b8c86f0ee1210644088468edb22043b6483790fe219a418c87f1089176e42085da8b7720dc2dd482f906216ea416c82f0b7520ae41685ba8fc720ac2dd436f8fc60dba5d4c391231506660d68198833706b40cd419d835a0672071c1b301c523862ce88e0928f1d344a34ba58ea249724cdc1bb133522260dd88888f2b00643ca4865803e21925d1c331250903860d980e0973b0e4497a4b978722) (q (ReplayFast.packedGroup 6 0x305e60b824483ab07541574b57a55a0e7a369cb570ea61d443a686d2a77337640808d0ea76f040467f53b58c722d429d9c65d0d961cbc9d8c6b1275f21c441f53ad8802155a9d5cdd50e5e37629d4c27119994e9e6ef872f1bb94e9696281c4a747033c069806303494dc6156914d26e14e86227939fa4160fea3cbc4550f2d4e76138826d19694e6e0128ba895871d4c3a68ac2a3c709b432e91e2a72f0884591537f869637729b9c6e10dc62cea5abcb090ea61d443a68b4f0c722d5a9b5cdbf1b4a0f346cb5369a2de19a48b353639b7236841e68ddea6c31b9c376812695872bd455f8ac2964f0e2c1c3838106f2325c64583cd19092bd658487530e9a2bbc31d8af490b30e4c42c4b23804608024cec7530e9a26745848b230c722c9a9acc24d16714d5e91081e688eb009423a5295879a4a529a3d2e507814a5653883c0a4ab0be436d51bf83160ce408c51ab8b0246a6199818aa33715d42ae5177803e0eda8a8c33d04c1364632586351a1721148b34cbb84e22f225e1ccb91976176218bc6cb0c190856449821517860c5a615c3c70c392f268b3916f0eae2a949cb4bc384464d9413385ef22ce45bc121824907b3006c0ef43d7855e0ab418282d522a10c5e44982150bde459c8b791bf07ae47ec22790b704da090c12983171de10f5e8df916722de224c10a85ef179242ac136824304a63b9c18bc017235109be27283c4842b085418b842323f6113c13791fb089e112c21185db0fe2459c9cc88450eae099c91d8253220e2dc47ba91ab1de10c5e5e482150bb645cc9a3426fa4d6441a10acbc9042a459c9cc875707ae094c13783fb07fa113c2959369062e4dac133926a84df176c8b991670eae09ba1ebd1670eae176c8b9884522de090c91d826f884609bc227917684df4dcc1ff81230a563e8210ad1bf1792224c00d8839106e20ec436884122ce4e64552875711260f5c129821526b6113c1ec926b18563ddc8cd80630bce002a10ac3d704a2094c1258839106e20ec42085db22e6459c55287571126099c137821507f60ff4227863f0a42342c61a883b10da459c9cc88930d6a1ac42748c2b0d962f0c92a4d0b82860c649bf4215842a113c1eccbc51a15085631683d907fe1904290872d042a178c18c8716842b08041038221042a363e272924e87af176c8b99167154a21143ab916f0486091494a923b060a178c080842326ae113c7e94215884618b46c890dd1b1e395c94983d704294d5e1ff85210e2e1cb4320864b21ba048c7ec5295a2ce21143ab916f04864a5491d84e509d2108c7e951bf907645348b3916f17924d5c98791670eae46fc2278103203546fe8fd91bf07fd4d5e4499345858e2ec296ac44f07f51d663ac87f8a4ab2f147bc524d8b52117267eccff19fa0e3a74ad19907f52f265e491672732224c00f85f50722002c74a924d0492094c0ef8207044649548c28edb00ba3d6a92ac103230a3ad402e8f30a49b007c1c8800b1d2a459c2ed9173108a1d5c8b785f50486099c136923b26ca106c1db83c7268a4954081924d20353a568b39399108a1d5c8b7801f0bea017c0318e950492094c0ef820704463a2c8c2c26d23c53a56121826704da48ec9b284291d152f268b3939910762104449801f0bea0e440058bc90492094c0f181df040e461496a805d1d2a040c782864b0c1a0b243658f069d2b3a54164864b0c1a1b2c76052d5a5aa040c7c4864b0c1a0b243658f8aa5ab3cec164864b0c1a1b2c79e51858286017c0318e950c9618345e286cb1d2d2f26449801f0722002c8b39399107220dc41d8841108a1d5c8b78243247610a49ab8bc900ba4b540818f05230a4d841648f06a5ab3a549b0918505923b025e4c893003e459c422875722de090c91d841b17924e6441c8837107621049ac84d702064d8a93ed2d524f93a5674a80631d7d4d5e8b388450eae45bc121923b273220e441b883b1082224c2149356a7332a943ab916f08aa09c49cbd35b04854d6641c8837107621048b388450eae45bc00f824304e248ec9ac841b09ae2f22993c4b1264d053e1fe814f00f14e5616382aea727136c9c8c4b109551f6618585330fb21f529c7c5f50492078c159841b0c5e2f242588682a31709248c5538da0324e2e07f8fc2a7130b24157531588464c5294fc395253d4e1e1ca929aa70b0cdc14a838ea7071c5c38885792659325664a8c91071d4e0629083fca6ff3b8c44590289a170924211862f0c5a437477190df002e1b2c306867f040e342a9bec6cb0cfd46a68b3883b22de453412182492352077a9bdc42908463b5a9bcc2c122a94dde1508656a6eb21c43da53658bf64d929b9d1fb07fe14ac8145231a46214ca9b8c2d503d14d8600f85f526c146ae8d58e66a6df11441fd536d879e38ca9b5c5db0fe20c5c75c902923f6112c8d58b711c592f0e2ed87f122ce1d5c8fd8bc308960f5470c91ab1d492f0e2118bc307354da679a8f65167b14ac59e536789ca0f0a9abc39126ad4d961118200a6c73e248c28f8a96e30f545b8536183c60abc9afc2491a694d7616482aca6b33cec8c28f3ca6af007c20d8bc909ae467c2d780631d2e461474a534f82e601e295ac807234a46028c1c017230549d6129807698eb0abc38186969127224c43f92b522ce176c41d916f0eae2a948b9914d18ea4d3c9ab824326b6) (ReplayFast.packedGroup 6 0xbb4300936307224fe2367cb071bb11a663e18b9b24f5180e32d8bf68a130e2c1c3838106f2093c929434d973619121a4c24f04a631ea195c3490a42010c3a8874f0e9a0cac1a687130d82210c3a6832b00861d4435f85d10b8613dc1a485210c06142425646038baa170c3a6832b08ba010c3a886bf09b6182430183c70c021d4c2e58dc11b660f341e9844f1b3a317c54f8ae90d321b3613393a9238a1112284c34d0baa170c1a4845d0c12180c1e386010ea614246d286cd0d9e2a7c1e88699168d1b3e3a9874f07ee2c245f3866924d51b362ea85cb099610fa284c5d50b860d343a6874f06921484387845d0c12180c30087530b960e2c1bc83d30a12314c2ca84452312331413f8b210ca309c459945098ea61d3c1c583810a1219441fb8c03153e19dc3178b63039a2bba328c753089e2f5a284c41b089e0f463a9874f180619a45bd434d8656180417683c700861d443a685d50b9637249b18db907220f4c6318013076e106c22285e90d7e136c8b193c286570bb41e3860106564d8c6f2871d0d96135c6f1432b8e9e0d24290874d0c0601f438785e7069a1b2c34e832b1b66369495288928657179c1a683d307a20f34301807d0d3a1a8436685d50b8611743a783490a421d3438983050a120f1c30085d10b962cb441d88390bb61d748ba884d23320cac2ca885111260914123917704a6099c46b8bc3238a2c9a2cac3c726d64ff4629432b80fa163c3a2841b25aa30cc31886510c6a1cd42b3832b0fc90d362ea85c308ba180c03e83490b1e142417687530e9e1d1461c8dc51b6a476c1e891a71806106c2b3895510660d3444a87368693180c03e85d50b96170c1a4869d0b2a37146da83cd07a6367c6308391234e106c222845d23b625541338271238a333a2cac6010c06182417683c700861d443a685d50b961afc26d85950d9e4d8c6dc871d07a64f8463187b90d32106c222916319a21c7e0108ba88d9f0d24021874d0ea21afc36086030ea61d3c310834b0d9e1c4c60f82a9063219a4348866b1b0d1b3e17683c7094e154c38e866b27e20f346bb45bb8022293a2cac0430e9a1d4435f86c1078e37249b5871d0c421d4c3a7858b094e237c6e08677183d109e1c5837904f61d4c6ce8d87084609b459443498c0601f428483c70c021d4c3a787450baa17442e585c307160e1c1c083790d9e0a2c41c85db109a46643188633083611bc34c887d0496094c1a48423084e32141ff85950b761d9c46b8d93005247f40728bc301ce25421a4c601078e0a2c20d83488d9f182430183c70c021b3c20d862f0e3e2812535cb2d0bb61d748cc93bb048528169b585db084646648a38d92940737242118da08d9f47341768dc90c060f1c2ea85cb0d9e10fc38e93f50962010c3a8874d0d9619dc6e286c10d7e136c46f8dbb23d2129246fc7530e9e1d342538b670e251b3e3048603078e18043a98a9906931a649b542ed878e1d443a786df0c9601f446f86e30dc21c6c17683490d9e280c8e6868f1b81280e3a985d50b9610fc41c91a517c201f402187510e9a12c49f086bf17be1a841d08d9e8d9f1c7426b86ce8e3b17542e592730766006422246cfa39a37021a4c7530ea217542e585c3183a2f942ab8445087e0064265927285db237c38d864b078e1d4c3a8841b0c5e0bb4581834915160eda1a4c38b0702097495293fa85db237c325807d0dc61b7c2e585c307020de417681430aba0c6c58642ed8c020f1c325841b11be18bc304871f00fa0bb42ca834900fa4dcc6cb43498c020f1c325841b11be18bc304871f14050bb630083c70c96106c46f862f0c121c7c1a4887d0a1211bc38e874510560bb491b86ce90fb30c42118c3286930d24696471f8ea60edc545869914d51b3e36f83c70c9601f446f86e30e3a1c7c30486cf0e36180443e8a0388464daa43ec07d00861d4c3a8874f0e9a365c6ce84290d1e05e49f086bf14061a8497646cf883618043a987b9140a1a640bc842f0852365a176c8df0e3a14243a2846f10661c6c325807d0dc60bb430488df0836192c03e86e3078e18043a985d10b861b3c0b087b90d324bb435084fd18211b3e304841b11be1c6c325807d0dc61b9436f83c70c021d4c3a8874f150e2c3434c92ed0d422e849f0868f173e0e646ce42ed90fa1b7c02185cb0b861a6c36782e705da2df42ab839524dd2df63a98b0d16fa2d9e1548b66a7f737042118d9c91bf1d3c3a9864b11be4fea9fec013076d1abe39786aea7f71b7c9fcc04324dd1a6634c83b6a7ef20dc41c41cd839a09729fac4d71b811a661c583870d314fce26b9272a7e335c43358da0851b197414653efa41a0fea9f6c00f00a94fae10781e6a7d3007c00553e7975209fa67fc0ff19fd4f9632e85daa7c7196c2ed41fb8baa17440fd53e18b96170c253855687374ab41cd53dfa3ae079a425d20910954f760e493db85aa0acc15653d98e221c3c18c8558a4cf499c1fd53d78ed24d8490753d584922c62988c0430ea21d3498886bea7a7196c32f86211ba9455e1269156a7a3063c05852c7a58e0e729e7d17307814f3644287c6851b010c3a8874d0cc20a346f04d05820234129e5c34b1b054f2607f8d048f63196c3d853c78ba2172c25384d8a78b197c25984a4a787462466853c184da079a9dfc65b254a378a9ded16f0eae091c9ddcb0907fd))))) (q (q (q (ReplayFast.packedGroup 6 0x154452c84af0dc613f41a58db91a1e3634136887c91bf1d4c3a78a5f07020de418d8d490dca290a234c5710bbe2a543a7838b0702237c4a88d4908d217ac2f78d3d04ba345438d824f1439254644a863b11be177c3a785d50ba2172c2e180670aa2210c0b584af095a13f41d6834b0892487404a8a330c56283a46fc0890bc2177c2e1837903520694063855111be210a44ac571011217842e1837900fa049c314894f0802101444a81a9034a031c46fd387095a16bc236489580fa049c314894f0c561d341c58381143e097413080950bde05ac23445718bbe2a543a685c307160e041bc8143034a0c6c2b8807d024e18ac50f8895055d15c62ef8a9506f20e040a1831b0b860694044844b0ea61d3c1c5857114be290c37282af1b72343c43e823d143622560eb825c90fb1d4c5178ae9243a13b41a58de48ae30de41c081430636170c0d2874f0c7615c41848a45048e1b848ac487383a202c2421c0670aa2105a419c18f0603091c93b80b084cb1c6c56941978dc6291a044c5df152a17841c0837906020c6c1bc85df0bc20e2c1c080890bea1eec1328349003a065c005806503b309fc561419786f20e041c583870b96177c2f0830101121eec0c585f504ca0d2400e84cb022a4944011921d1585022604482af0562177c54a85e106020e2c1bc81d9108620cc0cb88d7133a07e413d41978ea61d442f7819703e6188a419c84307160e041bc8021004609fc9ce899d10e6097441948738bde074c9b18a39061234ea421c5d50ba20e2c1c0837907da0fbc2f7802104ba09fc419cac30f8b1424184824f1a2907662f085d50ba20e2c1c0837903b20fb41f785ef04ba003c005806500c209fc1a48ac283b317840ec89e50f8a018454e47c58bbe17542e5838b06f2112420a800300ca09fc07c8ac300aa074c1a441d986f2177c2ea85d10b960e2c1c3838124861f142248261082a019413f8ac303b20d223e2c5e125b502262e183790bbe178418081a50baa172c1c5805b04f609fc0128065019a1054224808900151eee030843708291ee63168ab483b317542e885ef03a607641f6805711ae2672366c64b0baa172c2e183f508ba07043dc844f16120bb492585f5168e1b32176c7530ea21d3c1c5838104ba355c1278b0505da2c0a3dcc3f5038217542e1845d0c96180433387530ea21d3c1c583811806300433a86690cee2fc48b38b6302222a943c8927b03a6099c12e85f715860eb43178bd68d431d443a78af515e2090c8b791670cd22bca328c5d507160de413f85c308c6162c20d8bd28b1709c4589447588a24e7a1e8c41b273d0a4602e8019072217542e88291076d0bb69b48242839b1c6c57341c18b16070417685d50b96170c22e81cd088a0f4454286cc87a30e2c1c082610c021d4c2ea85d1089e27cc23a86d307e107362ea85c308ba162c0e681c105da18042e8801907a20fc41db841b0ea61d443a7864b179a2f2c3508bbc87a31d4c1c5837907a21b4c325871f198209fc22a86508da71d4c3a8874f0c96113c6008c030c5e19a48b38aa50b2a49ea366c7530ea21d3c3258be517ce2f5c350c71b0cd22c2493592a687a31a8432583d108aa1c7c66043d18ea61d441e843bf89b60efa350c7530ea2192c22783d187a230022c5c1c1231a18043a985d50ba2172c2e18db30b160fc4350845d0c96113c5eb86cd12a91a8630085d50ba2162c1f881c1231a36cc3a9874f0b861174325844f180618bc2ca935324f5162e8c681c105da162c6d944758c96113c5de41cd8382463417686010ea617542e885cb087e0fb423a84db039a3674211864b176907362ea85cb087e174430083ed00861d443a681cd0da61a8432d86bf25d91a863a7874d22ce29ac8b78521048a0c145468713140511d617685d50b9610fc2e8860107da46340e087b908ea07342118d930da61eec35046d38ea61d3c36947bb8baa170c1c583790cb64bb41a5845d04f62672350c83b14d645d41fb83be839b1d4c3a8874f07160e045da8bb9176e1a8433b860515ae07345af4475872a17442ea860107da1d4c3a8838b070236cc6ce8423176a2edc3508b0b0c0a2b5c6668a8f04ba098402e84750fc11ee62e885d50c020fb42e187b91b3a108c27b8bb28f734f4c41d85db22ea1fc41e18dad1966364a39bc4cb09551cd621186a08da718b43178bcc8d431d4c3a78bb50c562ee22cac04307160e041338af504ba09849cb91c52739162e3a985d50b86192c227845d177907360e68a8e83830bb430087530ea21d3c2ea85d107160e042ca8dc50d42198c32d8dbb1b82162c95286910d1e365c1f6825d1ab60acc258824f03822b6c3028adc8d4336942ca8dc5107645d442082ed0c9601f430586a1078516566d282ed2622010c3a8874d0ffe482436082d5069645246bf44f5964635fa195c34b1b8a33dc33092d885db0cac2ea85c307160de422e82ed069609ec36942ed8b2a17542e182ed008613d41ca85e908ba0cac39b84db095e1c3415883c707160de4369827b03da1f143c891db0d4e4e5444945958baa170c02184f5072a17a422e832b0c02172c1c583791b4a0f4c3698c530e6a165239bc5c306561d4c3a885d10c9613f4609473584fe462422244f586560f1c3a987510baa17442e1862109ea11744058c1310e61eea38ec74f0e9a172c2e193d885db) (q (ReplayFast.packedGroup 6 0x2bd4577864b0c5227cc21f85ed15110cae0eb83810716097404485d50b8611741bc83ab1ab636946e4824f158609ec19580890756075c6ad824f1b920e041c5825d0ea617542e883b10e3637042f8842b8bd60fb497d936b0c962b6a1d8c7530e9e10aa1d5c1d707020e2c12e87530e9e0eac584844f254e355c127824322de0ec4215c1270c722c121d8c08916364bec8b3864b0dc201f21d5c1d707020e2c12e80890baa170c22e85cb07562bd45c585090c5e1c6c4f9843f07620e941d6879110510eae0eb83810716097404485d50b8611743a9874f075614245798aef0c52499a1d5d3d717910e6e5e7866108c10bbe33093af0d5d0a2e418883883af175404485cb249617bc2f985f50ea61d441d58d971b8236fc32582ef051618bc1cd86690ce22c0c0eb8b68851736fc2ea85d107da0a2a1cdc0890bea365c2ea85cb249617cc6e085ef1b7e192c17785df00861d3c3a6862f0e3637243878711060a0e6c41c9167106245bc305824107aa099c13684f518a50e6e04485ef1b7e17cc6e085f500861d4c3a8874d0d9619dc33a8dc50d7e4f1c5b281d715ed0bbe3a9875105de2f9454c86690cea18241cd43ab8bde17d41d584019b36108c2ea80890b96492c2f785f31bb61d443a785c308ba4bec5ed83fb17b2466433485da875717cc2fa83ab08461b346ce43ab8c96175404485cb249617bc2fa87530ea217445f28a990c120fb45da42ef8ea61d443a78be7153618145f5426580be05f404f42518742106c04f424b8c0e0712044c08904ca11b412582510e360bbc6e94251849611b404483ab0c96373c2f782508757099412580890dbe049c9d586bd08da09242ef85cb0b860e2c1c3838106f218c420d8253049e32546b18061002e105c04f817d0ab50bbe2f98251849e358a125c265075621f43f0826508da199442183ab0c96459c422863110fa20e4418807d0e661cc404484010e9e1d443a98c250ba2172c2fa84d9181a092c12882ef1b3a19e41638b6a85df15ac2838745096610ac1cc8c370fca0bbc307487d908609941d5864b00fa1cbc04487530e9e17442e5887d112a17d426c91dd181922561d5864b04ca01f4397884f08d921f61d5864b04ca01f4397887d08d9210e13283ab0c9601f4397846d0e36210c6f0887d8be6213e1278d6890871c6c68287e18be610063a880430e9a1b0416a866506962cb4904810119ce216c66f43ab84ca11b49db85eb0bde0eac38d920087570994093872f0b964edc2f585d1011217b426c866508da1d4c3a784011bc2367c2598c0d107218b41d547c5824e1d4c3a793b5166d1af63a880430e9a1b0416a82650112213c8a68d0b0cba374c9e585eb0be6373c42d8d628d47211431a446d8112188413286df0112177c3a7838b07020de4236841b0d461cbc9d586bd082e019c030831b1a8a09842968ace8d7b1b7c23686a327561cbc5a2874f0ba2172c2e1838b0702156c35e8de10e361ee42f685ef1b3e1364259825d15f11ee66ee864b1a1618ca35ec5e10be217ac2f98d9f1bba35a42178c9d1072473c0e28c3d041e31842d780231b111a8e03e8629024d11b65a287530ea211b439781270e361a8c2f685eb0bde36746b38839239e46940e28a8107391a8e03e864b0ea21d3c2b885f10be6366c6b28839239e46940e483a1056612c4349446d968a11b22b8c07d024e192c52b446d907236444268ddd0c6e17ac38d8de084cb02243a6874f0bbe099438793b884cb11b41328089080237943518d6d1bb2198c41c9167239e45bc2848c210ae11a8e6ec87530ea217442e585f50be617bc6d084d91bc6377c259864b0d96302a2b8c509048911b620080890bbe1d3c3a685cb0b86156c38886bd08da15c46c19159060a02242f0838b070e0e041bc8247048a09c4129824f199232546b18065004a1f822b8c10302023362236c46d0cc6040c6a2446d8ea61d441c583811baa196c6e985eb0be6373c12e8d630c96093c234c07d0d3a2c0a200c0890c410a3e8f291de84cb177c351419180424e1a044c5df0baa172c234818d08da022204ac20d02710226147864b08d202242ef8a950e9e17542e1838b07020de418d857108ca019458f80950c76064412e84011a7634542f5824f04ca34f2200c64b0322170c2ea846508024f242f58cfe88030e041c5825d0bc21d3c38d8b1d15a620f406483490f7205244f88091001506462f985ef1bb6091c32e9158812b177c54a828f0ae22c7c1bc8381063611a40c680890e9a0e2c09386290c561c6c4a78ad50802097413080950be6064469e45718bbe2a541bc838106360abc159828f0c962c7c18487691a7617bc41c87c525923452147c469031a022422585df152a010c3a8874d07020de403e85710636210c200828f10fa1cbc18487691a4e351458a86be90fb06342b885df152a2c7a147c7530ea21d3c2ea85d107160e045d68bab172218bc568825d039e17d42f985ef03ae2d7433b8de31bb60fb41474843831a15c425685df152a0de41c0831b011217842ea85cb0b860e2c2328065082e0eb422482af058e00548f5810f04ba02ec04b45718bbe17542e5846d80ce1544421816b095a0eb40be844888d302242ef85c306f215c444a846910fa06a40d280c70aa2210c9c384ad002a11b243ec0890896177c54a87530e9e17442e18a5f11be) (ReplayFast.packedGroup 6 0x10ac59b4617808e070401a80430ea61d4497d861b040e113c6bb930126ad10ae933862916650a361c0838b011e09741248035008e17542e88023004a2e0c0e08db107e2332c22881d904ce499c20d842322ee366a0ecc047038236c401a8ccb08a217542e883f10b86117c4ce865122ee235a047c001008e17542e181d90c2e0a340e0845f011e077c5c181ef19962c942c5408f808e0a340e0861703b2010c3a987510e9a17442e186150c3607cc0f7808f0d8213f2047c5d50b86117c3a8874d0d86023c427428d8c2e07641c5838706f209e421584db0d420a34172884f273a24fa350c0470002077c215861707160de413c81d90baa170c1c381c108be4e7435782390d4233045928b128d4310ac26d80430ea21d3435f80470ea6010c3a886190c2e4e7421584db0d4229bc59087e68d5f136c1c5838707020de4118828d19fa36c42768ddc88571abc0ec804700861d4c3a881c108564be430a46af808e00040ef861707160de413c803503821abc1188ccb1b624c0c56091628d5f185c01346a18baa0e2c30b80fb03b2001c0008005008e010c2f484ab095e189c5c98553013619ac5c2461783b20004023802500420704959842b808e010c3a9875107160e1c30a82350c3508de1298c9c83b30e2c1bc81d9004a09ec2ea85c308ba2b0a01ac04707160e0411b81c11b7e2e0c6ad825d049e10ac01a802503b110ae02381c11b7e08dc00e8b6e806b011c11b81c11b7e1e246298b831ab61d4c02187510c320f1c30d8207049e07143d3876d006a2dbc1c8842b07761a8464780d9198a002c03186168d43011c11b81c11b7e2dbc1dd878918a62e0c6ad875300861d4430c83c70c36081c12781c50f4e1db401a80d707020e2c12e928d0c2f34b426581031b7510ae0238237038236fc2ea85cb088a2e0c6ad824f07020e2c12e8b6f17520762213c2b322fd0e9612781c4865719842ed428d80861d443a686be846f1e3c6bf804700861d4c3a88da5038236fc30d8619040e0f1c0f387b722e60f0c67b84db09da1e346e241d78d5e2f920e7c7530e9e2822088c84d100d02261c5838707020de421484231909011e02381d70ba2073c30b85d50bea0fb2023c1cf03ae185c62783a50112177c021874f0e9a17542e885cb0b860e2c1c3838106f208ec11b8047009a013c12e845d07da044414683490b2a4a3413f820502320aa41a58711261213dc40589450aba14245908aac851b073c0eb861701120e041c5825d070e08ec1d2828d0b2a0762146c5d10baa073c0eb861707da17c404485c308ba0e041c5825d070e08dc11d83a500861d443a68ac303da1b042ea85c308ba0e041c5825d0ea61d44195828d1b7e37046e2864b0d962c0a146c429192e326c3698c8a83a7108c5ad41cf83ae0e2c1c081d3039e09720e9c089051a075c10384270bea17cc2f781d31b8236fc325842b107220c49b5860e83b317542e1838b06f2118c0ec4595801a2dda213c089051a356c12781d7040e07143d491cf22de02242ef874f0e9a17542e1845d15ea090441c83050ed21c446e4428d851a17bc1c0838b04ba175404485cb0bda10fc21384230657253c3a9874f0baa170c22e89f313a60cac2364427851a17bc1c0838b04ba175404485ed0bd6170c1c383791aa63674127845d1b26113c35043f9929e2ae431d8ae2851b0a343258426851b0a342f985f11aca0fe46cd442783ae0e2c1c3828d0be6175404485cb0be210fc4c8823b0ea6170c1c0837900fa1af421184291aa63214127800d16ee118c13f8595157d0fe614685f30baa02242e585f1087e108c3a8874f084e1a4c159894f03ae081c2ef874d038e1eac3d491cf23322114366864b0c7220e41fc852126c21c3c6ef46cd8d7a092431a4427851a17c42f989910962108c2ea80890b9610fc21386bd83ae0e2c1c3823b01121d4c2ea85c306f22b8c1a4800d16ee118c13f89f316122ca2213c5d50112172c14685f1087e108c4a78639080346b48c0428d851a17d421384008d5f1d443a78beb0c562b92336c42516f5109e36685d50112172c146924b0bea075c357864b0442109a215c7530ea21d3c2158b6b0cda3092357c7531b3a317c325842307aa2ed2146c1d707160e1c11b86af0d7a1b341468d668d7b376c32d937e851b075c1c58387046e1abc14682070bbe1d3c3a686cd1bc61c3c3888521060a093c9de8b0e8d5f1abc6b386cd1ac91abe1278839239e30a40eb43a5811217542e583a5087d13d631d926688571d4c3a88a7a87572ea464b432b849e2b8a176d2691059075e0eb80890bbe1d4c3a7874d0baa17441c5838104ba0cac38787110a420c141d58b0908da093c1d882410f921f048b79199239e0bb48b384f5039219c42158dc089eb1d343a785df06561c4418283ab161202240eb846d049e09048b7870f0a421f248cc82ed22ce0e041c5825d07621d4c3a885ed0be24bec6e0864b0cd22c0a176c38107160974044846d049e0ec4584844f07fa108c3148d930be20bb46d9446d9ab6113c6ab43ab83ae0e041c5825d011217542e1845d0ea61d3c2e583ab15e6300c325862d17b610fc2f686148757075c1c0838b04ba02242ea85c308ba172c1d5862f13e610fc1d285ed0f2218521d5c74d0e9e177c1958711060a1c3c29081d707020e2c12e80890baa170c22e87530b96))) (q (ReplayFast.packedGroup 6 0x11c01a8393008617a4140872f0ea21d3c1c58381046e35a412e884f039e2bd4146871b0dca378412086910f820e1e15992c8851b1d3c1d88af2846f075c140872f00b600d41c987530e9e0e2c1bc92a51bc21c6c1468c1f081e102c5c587c504f609fc5c180250f72002c00b8236851b00d43a7838b06f2192c31d8639274e2e0c13d8b3708162d2a140c0350e9a0e2c1c0837900fa049c5bf862b0806101c5ff8b01161209745a692a504f62e0c2b841d3a2b2090202dc1d70ea2010c3a681d30d820b543b4865d26c20d2c90e805b254a361c1368db303d60a043d9844b22de1f1412086e10c5601f202dc035008e0e4c02185e907020e2c12e87510e9e073c561805b05521a4490041cf806a100c0e741d38ed2199432e93610cc200d41c9804700861d443a7838b07022dcc6f081d30d1e4a942f482b3096235a412e824f03921eac3d487f122de0e84120841b15ea073e20581ce83af1d4c3a8838b0702075c1468ddf070e37949df850904ba192c2344387869636343a880430e9a075c36082d5051a377c3a9874f07160e0490e864b04da07ac5a88b4f0f6619a45528de30c8a4a94225850904ba2b0a146c04700861d4c3a8874d0c36186410383c71b720e1c2ea8de506961afc360828d1b1917560eb86630cb61b3a1c3c0470ea6010c3a8861b040e17545b787a71b1a45349e0429189620acc0fdcb61073d075e02380430ea61d4459687ad2412075c6ef861b040e4f046c68b830ca1075e335883b1082459c4228b2d0f5a011c1c5838707020de430086a10d7a0f1c0fd81d724a60a4432585e68c0b112c1e045e78c1e462c31a429187160e1c1c0837903ae494c30085e71bc62cb43d6866b0d421af40fd83c71076210441f88470eba011c9c7864b0c1e081c0ef82610522301466841d78d4219ac02386010bce378c59687ad0d7a07ec1dd84b1078e20ec420883f108e0e2c1c081bd049e097426581d70cfa18846f241d78ea61d3c0eb8ae315ce181433b81c28d7b011c1db9177002635b46538c628d4319ac01a841b086e32841298d908cd72cb43d685d50cd6377a2eac04700861d4c3a885d50ba2186c30c820707de08c4328466b9b4236e42f38de3107621042ed87f10baa174430083ed079a1d4c3a7864b0c162f3433a839e8ca335b428481c48c2f10dc43a461585aa2c422f3c0470ea21d3c95286911ada142443c45cb808e21622ccc019087d075e3a9875103ad162e225858a8b2b16641a7889089eb18e427a44f9894e1562236c0a7014a499a215c0e700a50fe644783ab89f205da1d2c17901c20d263b1879883b314a48e641cf8ea61d3c0e78ae115fe18a457e41cf84921d4c3a7915f039d074e0238998838308440f34089a46645bc122862f0df10136006929e806b011c0e081d303ca02249818047038201340448ddf03a6079401a85d50b860e2c1bc845d04f64bec550408f8612091a044c04d074a02242ea80470ea6010c3a886190ba2186c11883ef0c4e471a044c381071609740e981e5008e00d402187530ea217542e58387011e076430d8619046a0f9c21f859501120d241fc41d9811e0e041c5825d008e070430a92fb03a6011c0e081e5006a4c0c5609266811f074c0f2921c809b0e940ec81d30cd6018c0f280470382023c2ea85c307160de422e827b019e013430a8616809b011c02187530ea20e2c1c3861b0c32013411a43a583a600d42ea85c308be0e940f2838b06f209e43a9874f273a2ccc59b862b08550e963cb803483b3074c33583ab00c6011c0e0808f03b20e9400593870bce1c721d2c5d50b960e2c1c081fb002e004400f844504c2235c1d28ad68757018c047804700861d4c3a885d50ba2186c30c823107de0e449f441d38baa170c22e81d283b3023c01a842308520eac6cd41d3808e07040e98d8508da19440ec8047038200d43a985d50b9610fc6cd8423129e2b1c93341d98ca211b401a87530e9e0e2c1c081d904ba2bcc577862915ea499a328c04703824bea0ecc46d008e023c021838b07020de400f81d9149e4e5c9f3826083b3007c02381c11b62023c01a85d50ba2172c1f883b7083611145d48ccb03b211442c5c26724cd11b602381c1011e0e2c1bc82490c2a094c64b8017149e0e945d4827f03b10e962ea85d107e2011c0e080350b9610fc6cd88d70e69074e0478035008e010c3a987510baa174430d8619074a074c11883ef08da2e145d48d7707160de413c8cb508a2162a236c3a51aee0de41c5803508da09e465a845104e21942236c3a5006a11b42148c7f0ea21d4c02180470c36074c11885d50c3217441f7808f175111b61d28d770ea21d4c0218047006a18641e393a083a7011c3a980430ea218641e3861b040e0e2c1c38d4d046a093c1f381d31ae10e961c0838b17060974023875300861d4430d808f074a11b41278c1915850e9601a804717061d443a980430c36081c35087f90f521af41d28d568d7b011c3a980430ea21864357c3c707811a861c0838b04ba1d3c3a6916f0eae0fec1ff85210d420c1454687130a122bd412146a1848e09143178b8a851b136c16a8138811f0a341c5837904f60a3404782490c2f185c01a80470382010c3a987510e9e1d342ea85c308ba194498193010c320f1c13683c10ff245bc3ab824507fe0c142908a8d0e263632328c7530e9e) (q (ReplayFast.packedGroup 6 0x297c37e8563145e1d2e068874a8ac706d40dd892b14b21cb4133844b037606dc3218857109a18c4319841b00de0fdc1248411013a3aea285c44b02ae06d40db816d0bae17341c487190cae296438a86251a560fdc22a8a4d19560c76222805d14f502160da81b70bae0e240428657136902160da81b71366269c0b681570bae173418e89b90dd618a43158d471356268438987150c4a34ac22280850a16112c22a8a7b1955142e0da81b70bae49344d6431d836a06dc0b681570c9634e40dd88f908f20a4c45c81b912ae26cc4d38c2f03560dfc2e687290e562bfc36f89bb0e2e0d1c2c7863b0c7218946958bc905d62694342868d136e26bc285869d0ac50bae18e82eb0fb51d2e0548caa82af27b40ab874a96031d84395871493db1d2c0da81b713da05344d349ed82a61d2e4f6814b0e952bfe2e283770dfa1d843a1474b836a06dc0a889b28d770ac435d84ae85e320b440e84ee85db1d2c178850b05da1b424f6c1b5148206dc0a289ec95fb34ac2148c7295f30b8c1584af7861a0aba57ac5e515e7008494d49a9835e06cc0d688f9009626a2578c3cd243d2b8e138864482b7056c56ec57b03152b6e2d381a48d130bfc34486dc95ab0a7c07e4ad38a321362568c41708f61062567c01307692b1e2bb84449587094c2148b5295830f541098c3d0c1e2afe42087a6956b12c408d473f8b5a1cfa556c2c90d2d2a862a884ae953f006468c4a9d855e0bcc1584a9b886e104a3a2c625266519461a881e30e8a4a2a201c47b080612bc32884ac95330c5417082b0952b00348c34a8f8bf2471a546d167154a49ea545c09d150a0972544c25503892a1e0e491d703d52a160dd81b7002e0262540c267179d29ee0dd81b507120ddc06880cd004a09ea539c1bb036a4852537ca6f1b511abe8b986ae94df15446914a6b841a4f7c92d4a57a3ae0712527c3cf041a2d6a51ccd23079e310a504c0150131281661f820d19b9280e36a869093e71c6c32e89f19a1618da4f2c32d0e45274e10185d30b8a17f427e499d8bd6266636a861e93230c3c38840bf890202fa4a8c2fb05e6080a424c3d50d960e7c424861089f30b1c3c040d38aea166c27c40d181a20014069494f861a010a4a2c2ad04c70cbc158425f84be0df4131494387060dec179826103b524fe22b91d889ff001c00482a3052e033a27dc4ff0b7e13ea49ac3910b8216fc1f648df87220e4c2c1843e91af16b40d44895912a48fc158489586b61cd40d385a1095d224621b8942911f178c1028203055a0ac41a9829705f60b14021488d84ae0964021487d86ba169435d874290931fc442448798bf61872439c2210022008c2f785fb26ca07842dd820306b20bcc01a48658bea078242ec87310c1216605787790ff20f02427c7270e5616f42bc87430e2d210e2bc8728817f0a6405f80f89053146c28b88648fc71f8c41085308e9f166c3a74815890e03f2405c64b0c691ff621284008fcf0f541ce47e5895e12b428684fc8fc3004411087988f8b15f40eb47b9859e11a23ccc1df066e07823cbc2230bf6077c0008202888f16ec11085dd0405110e22385c908851e46008916a8f1f144436e478d8b521d023c4c3cf07391dde5528bce8cfb19f430847698b3a168c25747538a9e12ba3a8c22b16451d3e28783788e9b11541ff474990e221723a2c2f50da51cd61ad85a703511cce1ad85ab03511cc622a83ff0eee02c238ec35503511b8622580d7019d1b4e14e833100851b3e11185fb0c3d1b360dd81b90046004411080508d7b006c0db81b9248d1a9600e81148d4306dc0dc81148cfb45cc424466b8912194a328c50d0c43168c0eb45e78a9e105a2ecc42307f517561aa85a102ca06922e8d14d22ea0f0c35281e88b971ae499545c38a221b6a2b8c331055d1426284806f00e624d2284c9c500e2240a234c18708c30054089440b8a3e1b72203c54f0959100e2bb857d095903ee04f8099053e03ea1d8c5c70312131c1c7c11b022a0bf49214035806a4e121c5c03525010e0601a92f6862300d41884379806a22321a5c03510290a3601a9278850300d43a44237806a4a220ebc0350bb1010e1c78035806a010c31285ca83a72cc41e041cf869205e2093c41b0896105203ed3f70cfd016e2308646808f4c7c0e44043806a0e4c02380430bd2075c0e78a8d024e1c6c371807d0c5600d45bf8403046e016c1c5838105024a940e9428183ae016c1c583810ae22e0c0e9c25d15ea074a11bc1d700b6011c02187530ea20e2c1c0837904f62b0c12e92a50ae2361c30d826d14e5049e0eb81cf151a016c01a838b06f208dc093827b0762100c595824903a5049e11b81d7039e2a343a9874f0ba2170c140834b024e13f460a4281839e1484140412783ae049c397805b0c964e9c5c1884f03a50a06021874d0ea2136c35f84af101508de0eb81270e5e073c290805b0ea61d3c2e885c304da18ec5848237069636d427e8c15095e1ff211bc0430ea21d346c486bf09b645e46bb41cf83ae00d41c9804700861d4c3a8874f0e9a0e2c1bc85e9050208dc360834b05aa09ec0e792a5051a0ec42058b4b0c76307a1d8cb8b0f890a360eb871b0dca454c6c341cf87160de411b834b04f61d44021874d0d820b540eb8047006a0e4c2f48281070209740e78ac3049e353413681eb0f8a1b948bd423783ae) (ReplayFast.packedGroup 6 0xc842b480850b220d141fa8535104e1f5c18540dd83760dfc2e687291a8e1bac49e402b82ae06d40db816d010a06ec0dc802b01ba34ac06f8003000a018403280e118e632ac6218253014a029c0298243078e1f0c10b8d2281bf106c0dd81b706fe17341c48377082e104c31287291a8e1e3454581bb036e0dfc1c48c7304c201bc12980df139a1b8c4e840e180c2019463980d91955037620d81bb036e0dfc1c483f515fa0274049c6bd04b900ae0da81b702da055c015824f005b1af4689402b82ae06d40db816d010a06ec2eb85cd05da00ac695844508da01ac655805d005a310c0108a730b16032a016c46d195606ec0da802d07fa20244079175229a1d7412182670a16032c0128cd51a46345c1e083c5005e04bc0f4402d812611b461785910c6e18d42b3802c8127214c42a91990eba0fec2858242805b06ac0db81b908f203843bf87630f3e20bc0cc819d02660d8c1a283a512b900ae0da81b702da055c0428c2f037606ac1bf838907ea00ac130806b0f2a34740168c43012616440e78cab014a037412187c90f821fc442683a1073a4b8c31b856d0a0a1f8a0e7c3f5014618ac69187890fda45bc42282410c6e18d427a80e10ece209a049c157036a06dc0b6802d188606ec1c4837f005609843ca8d1d05da01ac04980850ba6175c0e78d2314720fbc3c489f70fda211431b86350ae60e941908b88839f06dc0dc80a504861f243f88785074100b60da81b702da055c1c4837f00560984176806b01260974042837700521b3468b81ef195609e405291930f82213431b8635052611e4072802d13be2c5c1918573039d00b60da81b702da055c1c4837f0056098412e86cd1a2e0bb404981ef1956464c3e0884d0c6e00a40358085063a00b20f7c1b703761e542e985d703720084215805104620fb2016cd17036e0e241bb8cab04f2029490c89d50f8215a442686370c6a0cb4149847902f20d24072402b87260bb40da81b702da055c04285d70b9a0e241bb863b18e611243208347005a00ac65580a501b2029c55b8c43159a101413c402b848a1f0442687c3229a06e44bb839300ca18ac55b8643188600ac0f381ef14cd00b60dc897700260e9c621802d1591190631d8c73037225fc320862b04861f0c3e0914d109a193400983a7188600b456c464d80ca2af40dc897f0726190c621802b03ce29a40f7cd1703de002a321c1bb03720084029863507ce192c69c464187260e241bb8cab014a03640538abd18862bb413c8013080b101453e463b837606dc0308015012d0d1e0428591068a0fd40da81b702da055c1a38cab033a1e8441184f50c56489c121462b80ca06ec0da8267019600941368d1689eb159c3758534868f055c0da81b702da021405282430f82213431b831d8dd60c743128d46863b06d40db816d16f2351a176c157036a06dc0b6808506fe0e241768261138e2b8456585690b220d14190831d068e1b7c29a88270f3a05da1a3c37f0b9a1ca46a386eb15cd0c76236819d0f4248dc0bb42ed837606dc1bf8389013a0974542805d00c232ac2368d2a85d717ac36a8618832f2e6c321408582ae06d40db816d063a065c175808505da0e4c2e6837f0e56192c57f8d3885db02141758197063a06d40db816d02ae1bf42e6837f0e5617140dd81b70bae0ddc3a1864b1a7217e41a382ed0492093c1298d1318e648b446f809c868f34ac21191c71a390bb669585d70c55021604282ed06420bac0cb831d036a06dc0b681570bae1c543128d2b068e13d4314862b8ac632ac315805d249a29ea318c267019518ae0da837f0bae17341c4844504c228522b1c45517a513d62e281bb036a0dfc2eb838914b624b450e856904c201ac1d280a308aa118c52a4347864206ec0da838906ee18ac11e825314b624b4519856925820e92176c085036a29042b481bb123a233c1758197063a06dc0b681570b8a175c2e683770e86192c69c82ed0c4a1bf46958a45065a18a43158a3d2376111422a806b07490bb61bf85cd16010bae0cb831d010a055c0da81b702da1c5c31282eb148e18ec27a8a2485d706d40db816d02ae0c740cb864b1a720dfc38b86250e261b7c04281bb07120ddc19085630ad20bac49782ed04fe028c1d2806b00da098450f42ed836a0dfc1c48a3504e209b411e8cab1a2e287c012936504b90bae2b48d2b0c96193c32685cd06fe1cac61781b5035606e41a3858f0c7618e45e484f512de0bac510868514621a7417644f58c7234ac0dd81b507120ddc13f8631124629ec02e8c7315fa13d2318c5c50bae117227ac06d09e9158e2e281b50bae297431c845d14a1065e0ab81b5036e05b42e283771a8e158c3a081970dd61b9452e4197832e29022b1c1b5036e05b40ab8d470b9a0dfc39485c506ee296c52286f10e82298a285c267037606d4225874a863b055c0da81b702da0dfc2eb85cd07120c743948d470cae290c52c86eb14bd0c76285831d010a055c0da81b702da175c1c4865714a6158c38c87150c4a49322b1c1b50376175c1c4865712561cb40db864110ae21343188633083601bc124809d18e5142e18e81b50b8a175c1c487170cae189422e8a52863b02140ab81b5036e05b42eb85cd07120ddc225850b0ac61c5c32b862514b2298431f8d2b145e0fdc13f831d1499158e2eb83890cae112c0dd81b51256)))) (q (q (ReplayFast.packedGroup 6 0x83c09c4c0d878e1b2430f4c038a1a1b12242c4851805302e30f8c03854a195a600c6d50d1d2ffe2e0855a97fb14b48824999840e26625fbc5a50e752fc61038c2a8c8b19243224beb8446077a5f3c425049a2d4a594c2b316521a525f2c8630c8d2f8682f866317412f7e5d5866320092b2656481c497b716943a04b4585662d125ecc6d505d6187c15292ba93db20ec8a689ec97af21343194bd38316045a5e6c6c918dd1b3641f887101bd16ee36685ba9797106c2094bc38daa1a525dec6d50d7d2ee68908661223d1f863a581d70a7e104a2ddc7e1272e08842dd820303c20a541ac895100852ede1ab8742976b160c2244bb38d2e1a3c17f85c2975b18942f44bab9ff219847fd4ba1a0a219848294b9f8a5646c2125c42f04aa092a5c9c80904ce45925c8c65b04292e2e2e0843e971348ac31a4b85849e090a5c1d2b50bb1206e55f92928f3b1e7440d4b7f88aa2cea388c24f17f91a2e345871096fb1a8c1d0485d84e621724aac45512a92de6073809894af083c1368a5690bb217493d4b7786b209e2335c56701a9195632a866b054e0a9402a4b7385f21b725b7c35503492aae2288aab10a12dae2df81a896d31dcc3d546058c0a47125b3d17316192d962f985f120112d8e129824496c316ac0d24b5f9e0e17ac7824b5d9d5a17c47514b5ba02617d48184b51841e295e52b93ea969f01444448056969b10bc1944089861202225a5d23d078120ce22b827110652d1e2aa8418964b0f3c5924b458e322b2a599c24f181d2cae138845715d12ca63648610964f039c04b40d781ae02ba592d3470f112c861e68e44904f084c4134b1f879e0f02125c5db22ce20e43f88845239e092c1ce4ac9959218d258ec4d107ca2b3a351c6a30fd92c6e1e78a748527191414993ea962f0a64021424b849618d258ac2e30d892c4e27383c4909f213c99c4b0f879a473c8d28831038a0ca4316860e961b139c1e14b0b9e9e197c7a54b0981ea10fa583c5bd0b8e13da582c0432506174c27b4b03841e08347044b0182fa045257fc09722c2027a19bc33704b92bf60be855c95db0bfc36e4ae785fa2b86289924295b74ab41d24ad9836e06ec04b4a25879a28920bcc71b02f12b3617181fe8df31c6c37c4acb839218dc564c8450f512ade15987d695370acc545c24f16312a1620d8bba8c9b1c6432640f381e6026a0c4c189013d29a6157830514cf093c9694a638e861c3a530c5cf09f9297e1a880428e9710cc3a54a5d879e474252dc423259d296629791cc8c431064568862094ab0d4c1024a538046080a026c023009929462278a74949b0f3427692e8948b005426381890235290e0dc81b7022529063f983a094730a6413f4a3386be1d02518c5790e4928961e78e089443177436286c10a26169427b4a1f8456015a50ec2e3055927de0818f2e93db09b491449e59e6203fc78e49df84da4faa4eac20d2309274679789cd81fe3c6a4dcc309229526ce1a8831a935f0f3c1cf49a7a52e3dd24d2d29d1e951a7634e8f5a92bb15d42be84169293083c4a4494f81fe3cfa4a4c2d703d24dd43d8476389621d8a4a1c82f1f1524f607f8f388807100c20b493781fe3c82499c3cd0785233e25588cf095924be1cf92e526cd248e1e792e891bf040479548d781fe3cba467c59b09f921ce2a785d10807100c20c48578a2e12aa417c1011e5120a608181011e31209e0e386790c21208654b839e8fc734d415747d7907e2cb454888470f5a1a0c31781c88f431fc48c0479b82023c8a3cbc49923991e4e0808f268f1b139c578478588462a423bfc3cd16ad1d9e12780468ec706e40db811683f70f3c10681fa8e9710e40eb473f81fe3cd237ecf390dcb03fc79246cf8226492408d469d82023c72344c2db05590f5e13683d68d0b0d444a74595835a16521c5c05f071519462f98650876300541d8464d8cb64df2321c65b22d1190617a89428857003421542eb8bf20baa31dc57313c918ae2f8801d27e5099600a82648bcf018454d45d18c4a179a223c023088d172e2f787968b17094c12145698bde1b3a0a0c1b9028106761ab819c8acf0d6c56d45618a2e1a221b0c3610e7d157e1b088d68a6b1b34439440b8606102a285c391105113d628885ca880b17d48bb43a78ba218421d2c3d5073d0d8e24080f8869315fc394434788ae09cc5c340df8cc2037a18ec5610b7a157a176c4ed07850a4e55287b2842f0a5413c41ef852e0d643cd41cf8bc6177421883b708fa10520cec70b0333167c3a04179907220dc341415780c2105a099c24d163104be9a8864681c30e241bb827e81bf1cbc35a4085899212b2015c5d7036e037c0dd8085049206d40b68157049e344c00b809700c201742e280e108c606dc042824901be06ec0da816d02ae093c6898017012e0184695809d08360fec404920300ba32ac0158949047a02ba070c1b5036e05b40ab80df010a09240dd824f1a26005c04b805d1956018422a8d2a81bb17142eb8462810b0214049c37f0712024a042c0df00d600ac0ab81b5036e05b404281bb013a24cc49d88fd08360d142c880dd0ad20c840bc86df0f261e7c410819d0ac614d206fc02b02ae06d40db816d03760dfc2eb85cd071231cc130825301be111457e893681bf06d40db816d02ae00ac1c4837f04c231cc12981bb126624ec06e86df11fa) (q (ReplayFast.packedGroup 6 0x13c00786788c53013c0be86288cf300fc9488d048c5306cc0d6825f0b0a245a046c1b3035a0234314891711360414027817f030205f4007825f0cf200fc94882ae8cf34a2c3954629836606b404681051136013c0be800f04923414948803f03b61612046c107020a013c0bf818102fa003c17b81ab035a0124025887703b6020c25d862902ba023446446298072003c1eec8cd00160e4c1c88628811b06b40ae806707ba19e4314808c89770d6458b43dd959e121c3ef40838096012401c8107020a06040be85b90b6e16d41b6836b035a00a4041806700c6323c5068a131432284450d86070fa60f74400880524be1efc25d82190ce649723e9c39707322854314c4870881161e14f825a811b161c1cc8628810f221c3e9830a8103057c005404f809e00840408087010706b4007808311a20cf40458876810f02040278021036206b404381050119021e040804f0042021c00680e711a1021e040804f0042232c007810711a203bc02588cd010e0e4c00548d1836606b444d800a919b09240d680450092012c0ed83b50cf22334468839911a6002a468c8d500152336468800a9197020402781ad036222ac693408d91561d92040c04f036206ac0d981ad00ba020404688e701da02d44b7823d12e60ccc52f8d2c919328ec11e8a26811b013c04682f701da08dc6824679990209346a74629947e08f45164587945208f451e4585849e094c63b408d809e020402e808d06660ce4157408d836606b40c585850b0e2484317892c8103013c02e81b1036606b404088e7122e0cf46a24081809e01740769151009e03bc032805d000606c40d6896d00960204043c5850882041c3ef4081835a013c032805d142a021c07f8080810f31c42148d28810331ac2148cf2809f06b40438081009e0114024804b020a041c0ed862900f619e45098a19011a0ed450a839919d203fc68d408d890e02341be80f88cf3336c1268d0a8c530204043804f0092011408281db007206b404186291192343c4664629810e19e402740839196002a027c083036606b40408917010e0bdc0078105020e18a40f78919047a247419982370316013c2c289208c5306b40d9891b1a2a245a041c1b3035a020448b889b010e003431489210106041448d800b007e345248aca7d04f11c0e0df8d5c8c5306b40d98629123a0aa448d808705ee08dc040800d122e041c38189191a2a013e0d981ad124a106c0278225123e0ed41cc8cb704d635ba381c1ad0366246c48b81ef1a2918a6040800d036606b448b8087047a24640f78915020a344448d4081810e3414043833d1a7a06cc0d68b8112423514040800d11360bdc0d58351063608dc369800b14fa0a8448a804105ca24ac48f86070c5224b42c3872b0e0a1c0c2cb87611252055c6e58dbd0a5634da6a2c5b506d60da40d981ad15ba062c08281071252161c48d8925125a19ec6a4891d06a20c6c36f8d449a9319ec2da836b06d21bac6a2d2b70e45021e0d881b3035a239c0438d3d867a022c69e85c90315021e0d981ad0362239c4b6808712e608f44b783591471021e0d681b112da06cc47388ab06a20aa44b88d2d010e01ec078800b14fa00ec13c896b03b625bc657c1bf195e09ac6a54d3d8116266a64ac23d12dd02360468c949a77014417a8ae09a730564696d1ab001e0462693c0210ec9348e1ad81a29a3f0d6c0ac81a29a33161c3954679801e19e268ac9151a23076c687c1bf19b7336c07f8d109a1731c407f8c6a9a0b04141574c8f891a323a63fc2c918fd2b8619e8043053a2b8267fc29d22a12b8614f805082db0aa425784ad021e05b40b780630e6919e601c800a8a0f06c40d781b3035a255c02288f8864b0bdc57042e785ee490a15bc20f079a4a541e08a750fea1ffc8ba856b239e20c490481c70c2207a419282e70a0e19e415b87d1103212e467ec49b107506260308ad903ae1d2c0c44a5f85e6297a67bc2751a3d339e16d82bd05592e265c4824299bf17ac26684ad09562f0c2cd8c5f09f9160608981190b02062a2cfc5750b3e075a66cc20d2425334607b823307d20162667c5fb0cb1219600f88648c4325743104ccd85761a220eec2c90be60772665c2e30bfa1b1a437c2b110de0aba664c809198b2e6c5e74cc19e9e3ef40c79012996b1c6c8094cb38e5e4052650c169193b0d6c1584b6181962d840674c9b804a07f264bc587031532562c2818a991f0a9c07c4c8b80020b241568c7f8ca20aba63dc4ab000217c461c4c6f86b20a6c0214c638132120405d80fa8807178c20146218a1a1882630c5750a1a166c0eb4c39987249ca62fd1450d29314e21283fc989f05f404c4c4382fa05aa61cc3bb0e9e12b261bc59f095d1f1693983b70a1a1f12619c437076d2f6611884f8975b031c0b84095879e02523f0c5f917b11d1e02f87e08b2b1d1c2ca4b6587262eb22ddc0230b752d6e5b28b5a90e718944394a1f8046287a501c5eb140530062f58c00885700842154b4780ce2d1a618c00d01ce008402a4c2f82fa05a2615c0b10a420c140c6817098532a5c1d24c258892104a610c01b001e38fa60fc4890a1e0fba60ec3930bf6189493f4a538bf608ac5294c19a486171c0c54c158462304e00881e097e30e4c97e46458c8a2fc2608d27b15660f025f8d175229a0f045f881e6968f18945a34c0f879a) (ReplayFast.packedGroup 6 0xf6a024c1af007606b401e81b311f201244cf804f01de03b44d488b90a0e00842dc85b706da0dac01489a3010226d408280b70d36020c083808d00f5041e6678b228107020c1ed40b7835a06bc01d804f0042141c0d988f9117201ec01d81af035a268c01e81b311f201244cf804f01de03b44d485b90b6e0db41b58029020e057443d86d1136e02dc041c8050f7e020a05bc3db016e0ef435c89b082bb1ef404141058c02196205bc08d07b6180430489b70a3e4952046c2f7077a26c428984fd09f60b942cd8351173212b2040c1af035a268c0d9808111f1020e1368218810322e431e807b816e26b2027c03b035e06cc0d6804f00f623e464789b5010226b41b180bf053e268c4d0827104a63192040c1b3035a06bc47c863913760d7431e8a39134501ee027803d007616d41b483650b6206bc0d9835b0e6a06a42af81a30b8216840a1800f011a00f41ad81a30352003c39a85ab0b82157c027803b035e06cc0408039191e03e44cd807b0532041404188bd13b62724005823d02c627a2041c3bd0105041645f89cb13ba002c11e816313d5020e0d78cbd04e218e44f14081878e02041ad81a9001e1cd42d5804f007616e42db836d06d606bc0d980291216241c1de8c87197a36bc1ed88050f7e020c47d805504e2086c01188ff049a085c47e4083997a00ec0d781b303de08ac04188fe810300f41ad81a90b56157c01d81af0366020402481ef120e244c31f88fe810300f41ad81a30352003c39a81430b4217042af804f007616d41b483650b6206bc0d98081011b023444c890b1206244c48680410016058c48086f112020abc08487d909222422046c039009603e44cd88bb0532271400589d7047a058c4f340818e6a0d6c0d485ab0b82013c01d81af0366020447d89c1137e03e41de8299197a09c44de4081878e180401e835b034606a400787350b5616842e0804f007606bc0d581b30c0e182403d8c8f1216241c02a8911077a0014011840b02de35cc1658651041e355203dc90f118600e407c899b00160a644e7816313c208f44f7404f809e1ccc0d7803b035a00f40d988f90072013c00681af035a22e49618282809f013c03d81af035a00ec01e81b3010200e404681051359041e0d781ad13462c8c2fd86590c7a26d2082c1ad035e22e42d78457195203fc651407b835e00ec01e81ad0366020401c807b011b0d6c39a81a3117e16ba040c8f90e6a242a027c00d007a00ec0d781b3035a013c0028023008200e447c8903120e025c1ad83bd042e32f413888fe809f00f401d81af035a013c4d489ad077a01ee01d8ced00f603fc690407b835e06b445c877a809f00f417b803b035e06ac0d9835b0352157c0d185a1111616bc4638899118222f402580f11176010c18883bd066a36dc37188c4807b06c401d81af035a255c027835b03461cd44b2807b0abe06a42d5808100be06cc47280f112c622a401e891512b500f603d81b1035e06cc47288a9001629f401e895f077a32f4041c26b1ae502060d781b112c625a40d988e5191e18e44b3407b835e06c4008800d04be16144ac404f835e06c401d81b311ca06b44ab80b3004222a43b2403b80f6013c01d835b036206ac04182f30672010c0ad82a901020a7c25d80ed054e1cd404681430352157c2d5810f020a041c11e89930c7a2652083c1b1130a261c31c898a820b16d41b483650b6206c44bf897712fa25ec4c084910de21f62046c1a70b7a062a040c00f00f600ec19c81b103660aa41ad81ab05e6010c040829700a2008c010827c810302044758ae1004206a42af85ab11ee18fc478408b810e1c8a041c07b009e00ec69c82ae810323ac474823d11d901ee01d810500f60564157407b80760d6c02781a50b7a04140c58333055d013e01d835b0356013c17b807b01ce03c4041407b80760d6c03d817d034901ee01d804f05ee00341ad81ab036616842d585a702fa04140838187034612a40218a95238a178445184ff114a229c450829503c6124444e8703113d013e027800d036206cc03d80e700ba225c005407b80760d6c0d5808101e201ec041c0430306068a03dc03b010203c468f807b01161cd4027800d06b606c417982f503b6348c041800b253e22dc45788ad116602340df82791aaa357416e84e718923efa046c8af047a22c2041c8b500150206027800d00760d6c0d881ab036634ec02888e905ea07bc475823d11da056411b81a7054a16ac47a863d11e1013e01d835b004205f40d1403b836206ac0d981ad009e020c4738081001a060c04580e701e225b4046802316ee25bc11e897314be00ec0d681b112e225b44b581db195d02360d88083035a0204027805f001a22ac0054081836606b40d8808311ce02044b6833d10ed02060468011036606b40d8808311ce22ac027815d00764a444b9808119290576124808d002219040d981ad0362020c47381ab03b60ce425d896f047a0aa44b94081807602040f7408d810606b40d8815d03020232040c0812545060619e825a82bb06cc0d681b10106239c14f808d8b0a25b2041c04f001e05f40c0817f020a041c04680390572161c04182af02ba0f7215cc049020a003c43b81da811b02340838105001e16dc2da836b06d206cc0d6891b124a24b433d8629037a0ae43e88819097219e494581011a0119e60d681b31136))) (q (ReplayFast.packedGroup 6 0x285a06dc0a701b6340a1c2c0a71a06170c04981bb036a0c140b38245048e099c1388ca50196000456c8c6d0337093406dcc4719b9029e3b180a718da005415981bb036e06e43ec800500be018466a8cf50126027420d81150962040c67c86a519d61af466e8bbb235e081c2908051005612bc50282a90a0502ae1828046814f22940538ca50ec60acc0558cd5020633e4352819b00ca029c6528763056601ac0558cd5020633e43528ceb033622bc1c285d101b634340a8815310790e162eb85cd0891036e21781b5036e036c0d5c9ab00da28520cdcceb19aa06f403581b5036e0dfc2eb85cd071233d4220842501b6066c4d5806d04b628520cdccf519aa05440a98be681b706ec0da81b7033502ae0318584814f01ac3b182b3037606d41bf8389014e036c35e8cdd04b609340e489170f5202ac8da419b920a051449040db8d7a1d8c1598cdd01b61614033824d19ea0f6c0e440db99ba199c3b1837f0356029c03582b30ba606ec0da85cd0712335406d81c90f561ea43b9916f00ea01dc0cd8ceb09b2109467a825b026e245c68681490a9e24ea0d5c0a70ec60acc0d58cdd0d42000c1c2858509c233522c2c1b5036e05a4182860689c3337412684e08a07274c67144e1837606d40db8917028a23f21c2c06b11590d3e0a28074835706dc0dc801b0229029e0db81b901b230fc0078115014e04d635e80db849a3372053c0d9014e132c675842f0269029e06d88a7014e0e4c06c8c3f001e028c03581b706fe0e241bb806714fa338c35e8cdd04b609e4126826b1385036e05380d9014617142eb806d00de119406d419b8996161209acc3f001e04d206dcc3f001e036c66a810319f2132c67581358b5a229206dcb4713e63432053c76301b2036c05182b30b8a0e141bf85d707120ddc67a80a7099633bc22f8b0508a2229c0a1813500da01bc1fd8807239e1af40e48cdc826b33e467a8c2d0b8a06d40d581b70b9a06e44d6896313fa138428181350f1616cc3cf882d0336148c1a7834513fe28044f4870b0aad229e67c810319a9029e67a80d9187e003c051806b0b8a06d40db85d70b9a33ac2208425114a16b403689ab014e117c4fc48a58d7a3372451c1b5036e229a3b1c8a50ec633ac451842f18d91d8e4588ca50ec6229467588a318da290c1d0800f00361fb461f8cdd0ee2093465648b18ec6229467581bb036a290c0018001001e033461f844b163633ba457c1bd115b0dfc1c4825a915306d40db88a89157024c93648a980c605a2453c55100ce05aa452c01d1485228e00a8a429143040407f8d30913f03fc68e4125836a06e45118983024a2e1a44ec39b1b85226e1548a4291331af46af4897841a071a443d20503d51c0e0da81b70e0521ee3fd88710f6118a631492188c0f093402340a5837606d40db86071282029455c806d13b1029605280a9149121de29083fd07fe112c30348199012203c8a688058eba20068ef91a324311f660498ad88fa7456409b4509837606dc28489f5129601b456b47d18bde2faa3dec09301391a960db81b909961a921d7c3af09591e3e2fd91c68e1b1c3493f478180ce05a23b2c42904a627ca303c1bb036a181c3b2878100e6245c05589308f0306ec0da81b711fe02ac47c4765836a06dc03880a700de2682303c74300de181a3a1c1bb036e24e403989068e670e141bf838906ee30ec64483cf19091cae2e281b5036e173400483950e4f155c0b5470380c605aa371c27107351b4622a8271179d19ee1c58cf483ff088c2fd81fe8cf3106c5a946598632154c0154639a32618a68a791de8c1334ac07f8cf48c0f06d40db89db014a26b22e1c5c506fe17341bb831b0aba00aa2acc5c50b9a156418c85568b73115c6d1844f08aa32fa2dbc65b24b90f6e3d587a9233245bc1ed83fe8b6b09ac5a845b188a20f022d6c1b70372290c08a82b309624b2a2c3c457078916160818cf88a570b2c15645078202324227fc101198d124600d84908953197492e435b87260d6a248c2d3148511ce1c4837f0d7a096a1b6c02b0ba617140da837f0bae0ddc1b643dd8b8a06ec0da85d7004a117406643db848a1484182802a8717158c652436d87160c6a1b5c26d14d50da6136844f24cd0d9626884d503ad0d8e2f78c1486b70084239435586ae0c6a19ec2bb05590ce626b85f10d290c462fe86c485e70b242f9869485bb0f3497442b9884a46ba153c3551939098e17182631439086e2fe8acc842f12bc256850d0b4613f20f9c5fd05c6058a0f7c59b095906fe393872b0a724bca0d9c00103e6076a0d8c06501a906b60d38a1d0ac20b243c784aa834f1b6c2e188568303115c323416384060a5c102415d844a09d459141078e4e210c9928728820b0cd418d40ef8e86251c97f40c385fa0ab2060c5130a3212aa05ed143199602de2888aec8167088c3c0408d854603f2041cf59089e3d5a040c5ef257d013e02f80610ab90126024903717fa43f2024c045221a14bc81c40458a5614a4820403d87264bc201dc00f009200f402781b3007606bc0228899004202040054045804206bc022804b017a02cc0058395117622f404183bd117e169c28984f6810733b40808da681030d6c0d781b30182030c03180b311fe069448385ad0c7e244a024c04f004200ec0d781b3035a23e428388b9009202d4005407b877a) (q (ReplayFast.packedGroup 6 0x29c41e140a5802a0622016c0a50b9a175c0158441005a00543ec805d037206dc08a84b10376024c936841b00ee0e843f680ff0eae32ac22a83fa814b06dc2e685d70056110400a81bb012649b4304402d805a320c00a8093005a320c03b81bb036e49b444f402d8b9a175c015806b005a1102018c4cd05961a5a015c0770062227c015803100ee19640524073914201da018c1bb036e0f6c01880730f7a31ca039c0310056024c32c81bb036e0274036c50700ed00c603b8093006210bc08e806c806301cc018406d836e06e44b081bb037225e403688ee80e706ec0da81b700e626ac036892080e706ec0da81b700e601c447c411f801e0d6a054c077037606d40db81b90252047c054813481c325d4054c8e700de255a015c1bb036e00ac05487bd190502a6015809300ee06ec0dc86bd1aa20934018811d01c223a2052c1011b3100c60dd81b5036e28544d0806f122d00b603b810101fe36644518d1c805700b40dd81b5015200ac04985c30e5600c40528dc71986018c0a3929b019a032c13382470f82473c007844b18a2099c35e8d59049a072492d82b31af6287444e41478ba6175c0108da307de0e1462840a58b86024c212814704b60fec06e880f014a1d7490d425b837606d4225825b0e0603442908267241a314a12dc24d0a05051e03b81b5037225e408e8a1481bb06ec0db894d15be01b44fc40a58b8606ec0da80dd1152018c06580011136051a018c02b012602a401685c50bae028c018826708c602920d5c24d263e2a22018c09300d606ec0db81b9048e09843e487c108961fc48e781ab0d7a3564126825b15120acc5218117001e12c4628839f01b200c447441ab836a06dc21281aa84c301dc0db81b9048e0c043e1811d240602bc07080710ab503860db81b912b201bc4bc402b815200ac070806b06fe0e241bb827f04c2094c2178ab881c3099c01580a9005a0db40358077020203fc23986bd014a0f74689824d263e0382236c077020203fc6c088a31a2d0f764518cc6870b0f3c284436d805617142eb8464805702a401685d3037606d42eb80650056099c06880cb0896009401083ef04da35d462283cf0a120f04124875880570db403b810101fe29bc015436d848e1f048e787c90fe201dc0db81b9020203fc35e80e11146226412681c90566290c08b800f096226bc62b40e186fe0ddc18d8d13055e0934433402b86fe0ddc0158703063502a601680a901c2319c0cd8c89037606d42e18c8d00c61c0c1ee852118fa0db413380d10196112c01083ff0e66482a1b6cc8900ee483c123844b0f8629cc8ba914d0e6607ac09683c281c306ec0db87bc815300b4054875d17a902a605480e1033701dc08080ff1922228c63940a9901e06ec0db80930b86027464f8c8d0e9a32343f981bb036a06dc0dc85210a5205ac6488003000a12b4258839f078e014c399402d8b8a1734182802b06da013c054802d0d7a31e2016c305033600b445188a901520e1404984e1084a11b4281c6bd196111b60da81b70357140c0d5850300ee06dc0dc811d08da156e03689608a0701dc0dd81b50372248408e88ee89c31af46ac43858d7a3542054c3050056066c1b685c50b9a013c01688a31152024c157838906ee0e146418cb91b2a093405482b307174b244034385914617142e6804f056614841c28c8d193e319c1658c990cba2dfa1c2c8a30a4209340e487ab2332314c66185c50b9a013c2eb882504b500b6182802b06da17142e6804f0aba01942068305055e01dc07f82b318e632ac016825b86fe0e240de824d04b6072405287a904ce46d21b6c305055e0acc158802b0b8a06d40db85cd02d2157407086bd07160db417183db1a8e31cc6a0824d0cc22c621b6c1b5036e0c140b4836d0d7a0e2c2e685c500560e142ae4491a3e6464a1edc0ff00ed0e1618282b10d7a03840da81b702d20b5415782b307090e2e6b583091a250e1603b838501fe0934639438584da01dc07f8d17150e344a1b6cd170612362a0cdc02b0b8a06d40db85cd0ab61e042ab414780ee06d40dc8135146e04744c6413580ee06d40dc8129023e25d2053c00f14f901de0538076815309fc43b4077815233d403b842319d502a605480a7814e340c26b80a71a0617c403b841b173902a60548c6d00ee10bc67540e1837606dc0308a0880ef01dc63680a71a0606ec0da849119ba093416582af1486038418280030002003c3f68c3f0ee245bc656823f0c623292070c1b70372290c08b801d09620e8467540db8f92214c12286370dd2176a03bc07719ea02a603080150fb101de03b83f5012606ec0db80a901b62b64936805d19aa329422a83fb101e1d7465285c5036a06dc2eb846304e228ac4ed8147048d036e0dd81b7013a175c2e685988153024c2e285d701c211740dd81b500ba03340008ad880ef01dc1fa8093037606d40db80a901b604d450a89c70336034413382430f9246641fe8521029200ac18c8cd4833702a41fa809301b604d40db89c7036a285422591bb060a051c4548cd4826b175c2e6844481b70e2c054c13518d901de1fa8093014e340c0da81b70b8601dc1b68c6d02d6000c0cd83f50b8601dc381867a80ef0fd42e180930b8a06d40db85cd0a420ff4403880f0ede1d741c281691152000c0278ca518da036c126824300ee11b40548a1511c2) (ReplayFast.packedGroup 6 0x1c3a39ac73502e123d62ee869491e7176c22b8a6c90e70f34439893291e3116420a48ef872a0084007929a91db47bc21b80610bbe1052475c4db0e6d23a62fc85eb1331101621b840491cf0b1c9ca800b055a178404948d38596095e15782ad060a0b54314423791a60cf416382af055a1b3c1a88093066608dc2ee835f03b6080412b928491cb0b2c50e440b88162882470c59b0ab9158e211856291ab044c0d948c988a232ea37fc45718210c46171831087b30f349b3422f80ba4b820efc043022608bc0ef435f85ca0874021423986ea0b7c11c41f983e644dc330913483e71994331913e83e307c487c866521d907c632e865f21e107560ea81f30bba07c41ec41f383aa0d7c19e81f30e822f6c39e85bf05c62c542e5935d0db907ce0f981f917dd07ce9ca835f1192075438486ff052e07cc10188b10036076a469c2c71439234655983c4919b108c9f748cb8cbe2a3219fc0ff02063f820eac35f067a0a54021833f02262e8c01a81d505560b8c0f689470e7a1e642ef871491930c3c021827b067b0b6419e48c7974e1d3233dc22b0cf523166738023143a17f417181f305620cbc10248c38666058464b413b82761c8a460c59d08f6014a28dc51b0db122fe030819a81270d440f181e105ea024a45ec517180522ee2fc8bbc8cf717ec591802307220f9c009887500aa121c03fca7d016a01fc33d48b984ea07f245bc65b112522d621782530c6d1ade25684ab0a6e13c402946138b4e2a8217cc2f90d6e184a181c5f10d2a1a5c1c8801d0c560464157811b06060cd464b85d32521184e3098ba483a7301422b81d2916710bc3c448b185524ce2457c3d30fb122b62279294915740dc0308eb8915322a41e6936c915345f481d48a798ba4b943c448a5885e2a42451c54f2469228696281c6913f00e404b489d885e0954565489b884a4c5a44cc4af0956148425891b08e3b05ac38e816e911f00540be8835009a166243bc8770bb522362288b2e8c230f5410981c7157e18423acc7f10eb121de8b987f1078621ce26d9391073d20b612992d2904b2d4c122852126361f2223ac42308e9206e227842325291f662278a068f8b10bc12a92c68f7b06340b54127a2e61fc41e0812707391cae000872a8f5309c48b842618aa2098425740eb81d602623cfc53b26151e2e8ba924e8f034fdc3404763879a2aec1944759a3324c523a7d1bf02291d2e2ed83d3255109862ef855100ce09823a3c3cd15762d323a1c51302291cce1ea8213161e1fd41e1472b82fa318a381c7cd17a51a2e2ef82a90d151be6255853700e11b4e257826184c212b235ec42913e51a961578a9d00691a8615282f500850eae31283aa8d0b0c5438b835d05610dc60028001013d09fe1b8837d04fd19ee14c80f88cb30d440494651855a0d44157402b80564d72318c4cd09551416282839924c118861f18b8c8c13093c1298eb28baf0c0c28f92428ba7010492245d18afa120c02945cd8a3e0c0c36c45c5849e094c76545c389e612ba2dcc2711eb50cbe19783530085076633281d88b6719942948b3a8b5b0954214859f8c962b222cccae7022916161298bc10dd609122adc2131036329a2acc44f04da483a2a9c66313f64d9a284d22103d5075e26481d68a0f1204046450388fa014a27fc65b22e113862538696897738fc5908e3c88e73f4c7f183d51c3111b6127926688c7145497a43ab8a7a105a1b7c3ab06dd117e823904f0a524172220c01d09960dda201c553255605b45d843dd8b42169c25743db88aa33241ff41978c96065c41d4229844a08a402143bf88f60f7c1db438989920dda064c01b01910e165f0866517410dde1bb84aa8703481c0f3437f877e12aa015c02b18fd0de60158c8a86ef00ac61c4365805612ea1a5c02b0f890a360158364850300ac6374261805618820ebc02b18f506ee0158402837300ac2cf41b7805631820dac02b0e8d066e0158872824b00ac3a5411380562232070c02b0d090376015874e819300ac32840a98056223a049c02b0da500d6015803480ef00ac1c0407380560de2038c02b069501be015828c80db00ac14040538056075a021c02b008500b69c182ae805706dc0dd802b00e600b400c88aa805b00ac3528077020201cc0168063000a000c037806d083600ac0dd81b7037222646638113022a093415983a300a6315c0e48b69195900b6037806d083601cc0158077036a06dc0dc8101254200b444c8dd7003a044c12682b305962b2c38d8dd080df01bc03b406d805602a403686a504c101be016850680db00ac352806d015201cc2e985c5037606d40db8071114613dc04980c906fe292c4d8806f124d03260dd81b5036e06e40704093837606e4049837711e606dc0dc896500de265a049c11d00ed01c62e285d70126117c2dc8070815301cc0da81b700c605ac05480c9005a1562038c1b701ba1d0c038806f139103264548072815301cc03181b5036e05a4039806314f6112c1c48001004a03241c28077033602a4236889b04da04921c4c0730056007401e4385805601dc08086a51b510dfe090807686ef04ac03b436d8bea2aba0cdc02b036e06ec3ca819a84c313fc03b425b80260d6a0c4c9fb1625051e2278a76814b197437c407380e600b6352802b805a00ac04985d30b8a175c2e680a5089102060088080826b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3443b4a7b93f6317233ec21307a619f48c74a73894e06746654a719de229be0808ea494c7177c0df870e94bf197441d4a558086131c668805294973ad407f8ea09493197441c4a4392ce0e7a520c4b125d1222610789ff12ce21ce3ff8872816b0afc4f74057800a000c02b8051016a0a644444a3fa302108c6044a3d895e06662fc8198837f06fc19d915486070b2c181410b80060c645d88555021605ba51dca0d05c63c3c16a8eab1de628e627686cc946f0b0c57b4a2d88ae2d0c5ea4a2b80ce066a514c26d0a11288e1278b3894431784579416d856205b41574a1b884212dc5204a19849a308a434c8690489285e0068678869f05cc36740ad849a036492d826b0f4e1eac9018773069e02b24ffd2090f5a25920b1c02502c51ae62f985eb05961a4e2cb863113fe045c15682af0b36030449684fd0d721a4a509c7f32629284600c843b07691936159864d116128362ee891c9413144c4c042e780720b9a17dc2f505f60ab211ac2f5046901fe01185cf07220f940098acf00aa49cc2ee807f0401281e3308b2c89ef143c27b42a386ea0a8a502c2291645030e17b80c28e571cac2d74a0180be30ba33cc3932585025e04b8099049219e24ffc4cb099a17da3adc75b01a200045b78159013127f61298b8893f31b2c32d93b093eb115c09149efa2aa0ab44f5c2d9008527a6227812293cf257428a89e388b6014a4f0c23300852776184897093b718940bd49d984224f024ebc309026e4f3437b49d3a4ee02ba4e7c37d109d0a8e1518b609397171c289842b0fbd272621e83b486830d0468c49c5849e1a624e0c4550d3126fe1398a8c890b187c2428618932f09c44cb42c5858a046a4dec53700a5066636a88bb0d8a0d740cc46918d221a5c28b925492372874420c2e312350e9e1e9821110820e9a4ddc20d114106e628a81b8902f15dc40b855c8cb33a4c1268f4a846b0a5c0f682348127024c15742cd803617bc163939509f20ab432c81e2827b0b3409e438d879a0e349c983c2936f084c0e346878d0e02da4dac4d318bd25361e6894c86bf0bd41af472b80be1caa463c455118d02f617180bc9363001463147e18bd61f821fcc32d07f1239e00d88e684730dcc11c430389ae0c0a4a3c313194106b619e81ac9183251c460495f802a257a0f9c65f03e522e601288b8877f17b41df40c985a603224d6c02519ed0ce616583389357006461945bb802216ea4d4c5eb1785196617a8658925b0cd449648c18aee23022e8c5150ba11d462fd87508d9b198436647db8daa17ac347833b17851c8e36285a50d8106561c88194856b1a145314287849e1eac3e481c50392091412182e9050e0ad41a187da8a47108c12791af2302148c3f687f322de21143d68245048618dc0e281c906860a1c191872305d249f20dbc92b036d268e36386c1160e24ac2d389a18a22014a4cfc25524b5266e605861892e7093c4b947438a1a1d0a4ccc50f0916014a4cbc26d1ea926561368f5693270404784498d849e108c1b4498b841e15ca4adc20d0ae709344ad407b8a0201ea1fcc63b0ae60fe24c2c077095d260e2d28bb6806b0d4c01a49818aee166c029497f8b3a11724becff901fe414209dc56d027525ee2b58e5d041e39324bcc4570dc525de954832a9213203c3ae8807239e46f2361ca1d05c617f448d4561855a12bc25586c30d8e17e42b045998b3613f42e3855c82ff05fc1868168858b166425542bf857e0b14021411785960abc31884cd0b2e045c3e689090af646a24bac6250a9e10424b9c2531d11055622a81550e9925c65ea8271198a1f0a4b7c4291b2125b641c864b2449236e5ce92b908fa0a32344c2710dfd12663ae8c0488df010c089822d03b51136237844c892f0afc344446f88de0e447e183951f92197c7e686651fa20e4c7e382cb17622e7c7cf446f872a3f243318fcf0cca3f4432f8fcd0bc212c424984970596243415782ad0d2e1a5449686b911b511361ca8fc907223f0c7e283931f8e338467285db22e61fc44b684990966125459d91cd07861134237496d87223f0c1c991811f8d25ae16991d492d3008402e80e716c1259e3f987ad0fd645344b2c1e912c74f6c0e3496184d646548c945e78a96179a4afc17d24d9256e9e0914f23cd23464688bce92b313b416b834692af1bb432349518de2191a4a6c3c114ea45d467e494b80060e262f883888d3309c434c8c048edf1dbc8d28079074205cc55a49478b7e171c9d64941800e17941a88a548ad738f483b821120c114161769173065511be237856b0a0924ee8309069079a418a49ccf45041a3802498c24f1d99160e2c18728925b1c14421492b8b82173c27b49298c4a10423c5c78b1011249e218805291ff23fc9ca4925841e2282361c2b1033a1b0a490c001000616742d080d4854b1b542ef85e305d6187c1528234923f199441c491d855a246e0b182b092330984220491780ce150c2e085bd184924562a185c10b7a12bc2d18c2492274d7492a82f292230f34176432f8d8a1b041ab8bda82c7058c1028951065d243e2f68440921b0b0c8aa446182fa1182485c42f04aa30241d04909894e058408b490780ca066a482c4c300a5240e32d93f70c85240600e85f511ff0b1c049c0930559138638284e091fb0b8c95548fb8bae1a5247cc4c9003217c41bb48f781de) (q (ReplayFast.packedGroup 6 0x136c2f88b5b196a1b2c03e93db0c0529e626d8c07095925ee5ff900717c2389c8058a7909b613c42798c07095a12c4605897b201a140c604497b872a2f8471384db0962302c227924f0ff21ffc8b792090f16106c4bd90090ffa3acc54a8c1590023cba4bdc97b1209302e0098c0985ba4022603c5210a9e46e48064a7989561d4c258900d089e29e4601c44120112ffe5f088c51c4d11d61ca8a95117e3cbc23a900c97c32f845fcd2df201d2f865e78be1200e0b8c1588bf909b62ff62578a7309552fe65f09007179e402c8c787f922de2fae17182b1060a1b0c0128bd51e5d2f868058be109b6463c3ff920913b12f86318900b2026197480b8753201a2f7e2278bd384da2e925e7cbb5202a198c8078661202e2f0c80483d5099a12b42038521238640325e1c5f108812ed680a865b2025105e20b8ad1176920860f483cd104126862cd89a0977b14a42ac4bbb8bae04625dbc44f0cd92e9e1268a28974b0f4c8fc81c0829f10a412981c50f56305c3b99199029d2dce25987808e4b1c9451892ee8d8f1afc5b986c697432e148f88ca6973f394473b820f1c851ade19a89b287771adc2a184ac86930cd41a4409f8032027a17dc3b5077611f417d4b9987be0eca4f1c45913c516e613685b8932b01941388994970314dc97748f5898626f40298b1b095d0cee47a833b0d1d2dde029851110ad0a9e15381a496df0b54529460f8c96183a5b4c64b1f110cee19d872896bf004c5fc434b80020d2a482c50d12092d763258ef2969b094c1278ece9397006433c450f8026143c28689ca968b17c45d985790109272600c84c313912ce612789608c1f0704425860e96470bfc8e54b218c9644c2493c3e100a5140e21a84c312ea140c1db4435886a249a58dc59b0b461042478c06511e11e763ce81769427106c0ec497b87c20eda4aec33b11611e8e00983768f171e2c96a4591901e284a1a2c5db08ae4f3a18fc26b0a12477c31481f5063e1edc1a2919907fe16443d1455f8abe268a0ddc0670aa206ea2b5c97b0ad6257410990ac962f123c3328bde962b040c81a4b078cca2c160808fdc95e704047d04ae181fe3f7256ec1011f5d2a862178aa0959b10bc351c6a3073926f62a189bc95770b5c91493750d69112602984490b361042550d2110b152a0e07f8fd6947704040818fa093533f5c07f902c9327040c7d6495d841a15aa307c2110c1d233e70b80ff1c55087e129824f1d91087610e821f0085213e12687ad180d210607f8ffa8f9b0e4418184d706720b2c54a85d70f992096127842315961be41598855055e1d7469a47e393522d1460046f9884618da349cfe509663f82345c3a125961fb4159916f0fc5182e2fb82b3055e0c1441245f783924b2c3d584b123324e042564515800a210226ac5df05621a2c9c143ad89ca21421d4c65b0cc643b21b2c65b03f10bee2ef876908ba0bec37c84ac85f7257428a8052857f03b45b042b585f62782112c1011d3907b607f8ea881f303fc751405780462b7c02b8751141a0b7c2ee8a050402081c11280f903da0b0c15a41c3849e070a15aca0d05c617c416a82af22aa0c1451d82b51da63b549d98ed0856b177414cc201040e02fa0f6cec90bee093c15f82af060a305a07cc5dd0046015c1008225040e283416f8a050ea22b7c1cb85f7057e0abc57b8305017e2b3474f40bf849e305a02bc023141a0b6402b82af0bba02fc0ae80e105be27bc55d8023141a0b8c02b82af060a0b7c16c80bf0bba05744f780e104ce091c3ae884f15062a8205fc023141a0b7c02b82af03da17842ef860b0be2004c53e836500d20ad408d83a9075a132c26a8055017e0a6407c841113de2ffa15ac2df05c60d04199818b15ba0c6c2de82b486cb004c1578023141a07b416c85e1146e4a441b2811b07520152305c057055e0c141338adf0c163b2474f8247020203fc3e48ecf1d661fc48cc931504c23b32305c057055e0c14133824f04821f0c8ba860b1d1a3a8c0118a0d05c63bac4fa8ee28c17099c02b82af060a008c50682410f9246643f882e3119e182c757810101fe3c24761931504c23c02305c26700ae0abc18282410eba2cb41338057055e0c1412087c322ea2b7c32d86630cc2182c34985eb1dea27d475646938d2617da305cea91e162ec430548cf8eba015c0118a0d15be0b8c74c8b2d0cb6198c74b8e930bd61a4a427ceaf140e3ac202bc5e100ae029a0cbc6610e5e065a305c0ff1d79015e0118a0d055207b41338adf05c60b6416f85df0006015c084813f05960b0c1b2804300aa09d41e3884f119e2834171860b0bee180457089931d463a94757892f1d51264e4c98af302023bc2579c65b15cf27ec1764ae196be3ab45738f128c17283417182d5072e17b451d8ae10c162d747838ae79d2e07e477a84e911e528ee51d8f108c172b843058ea50dfe3a12570cef70dfe3a62305c6cb0c161ec427484ed1de1182e43588310c96182a11bc01b046d2b7e2ee9397058e4e545d1879095b3177415882ad0e1602dc360487b90f624ca566c0ff1d652afe3d69209041e258e4b1885a9093040475141f7825607da413c831239e0f54109882710912aee75880ff1d89259641c8b2d239e48244b24ab990fa1c5a55ac65d15672cb4402d209100926de4db8aaf9692463a497c4b3125d2a8607f8ec2950f) (ReplayFast.packedGroup 6 0x1dc25584b1206e4074140820d135e07ec3f582b326e1025608c900d00ee410c25580950503132c8154095a092410c03b84ab096240dc04a9045079a0a0204ad049088e38bc04a90470cb6410c03b84ab096240dc2fd8a5305aa0b7c7d284ed0d9a412c47987d71e6e0acc0ae89ee888f111c815904300ee1cda223d037208601dc25584b1079e0a0697484ed1f49046680e9049012a411c32d89ec816f411410783cd14850256821863100ef02dc03b82e3012902de1409047016e111c82240b7816e0464815801f0bea0a0403b85fb04461f4443287991646186c1508077012a0d1e16f89ea82330a048239049016e0d1c03b84db206e046429a887b208904661409047072e412405b834700ee136c81b8e2f079e317497487fb096221c43d8801b023241142f784f48a27004401544f58bf6088c30d8c1f0ad10a0654b80b780ee136c81b900d016e41141408513136e13d2289c2b3143913d64628e2e850302dc8228281208e111e26d83470c064122140c281205602dc822900d00ee136c81b9043072a13244a585f1088e1fdc71744478cfa2f344db4363a2e624ca140c07709b6403405b9045050238bc0119037079a410c49992e903de1fd425884ad0b3613f42898747161e3aec103932e85031ccc81b40b780ee0254171900d206e412404a807720860b6405b822b0ea219ec8158363208e13d432d81ef0c460a041618a6883df136c1e3846325d213f425881ee86c730a482140b7a086412404a8e2f064a0d8c8238b5b09b602da1b1c11720850d1e16a8095855a0b1c04a41ff8442008c223803503f902a60ff80350b95025682182ad056601dc26d9037201a02a48158095208a26dc7178023141a1102054d00d055a0acc03b84db206e02a48238347208a26dc71780230d86412432d8af0868f0ac418282ad00ee17ec0b18f3709b628b481b40d38af6157205bd0370cb629ea054c2ad05660ac403b84db206e02dc82289b71c5e008c0548a0d0d8640dc82283cd208641244c183470962034c346839f0e1e1fc4195904a868f12b45d9859b0af2499205bd043056201dc26d90370bf6294c2f58e2f079e02dc82486d5068d02de8218395206e4ba44bb84b120961c342564077816e01dc822901d09b6410c359900d06c640ac240c5f508810d8e81b848106c6412466683cd0272081c163939517de076c1a881130e8e3aea359d04309b6407403b9045016e0d8c82484f1206e083c607885b027240ac3d783c707a6473c71784cb246a2b3c4c08a8914223aea321c1d71296002a1b1d043206e0d8c80684810056411c43d87b1205621ac2fa883706ee024c25882b30c851206008801f1c5e40ac1ea8a9286c7410c81b820f181e216c09c902b0f6a0f4c4388e2f0f62004c1c49046816f0b5415682c7016d0d1e1ca87090bd102de81b84db203a01dc82282d520860ab41a3902b1816410c240904900ee0b5480e82ad09b6411481b8347205640341078363016e411c15886c1246a159e18285210e1620f4825448189b601dc82282d5203a40dc1568347205640341078363208e25247d24363a0860ab415990370be213241bb8013038e2abc7174347856624cc3fa91cf23c20b1c806407780ee40ac04ac90f208501de166901d201a01dc2fc84db206e410c1ca8363012a0d1c61c8e2e86c70d8c82390490cb60b54119d1ed056101de26d901d06c6159c824904309e213cc03b900d208640dc04a8e2f072a30ea03bd043201a411c81b901d05aa0ab44a282b105660c142408e2f00ee12b42588109046619748258a9914aa0e0c3038ebb145a09ec4b48f3684672adc1564077a06e40748069043055a0acc2408e2f05620c144a29047033a1b0436b800f151619748258a9900ee010c1f480f7046628b433ac05500423cda2b3c567201904662e68b230231159e80e8363208e136c6169037012a38bc32d9043072a0d1c79b8a951d7610bc12a883f13e22a4443886750d65120662e8b49112d0d8e82185eb116617e482483632056132420f8481201a007c1bb44819c5e0834821894b03ae0e5400580191d7630b40f487af239e267a1b1cc25201a136c81b8379059200ac9ae83630006005c16a85671c5e0d1c1e78f370272221c103826703ba032c06a848115a9309626d8c24985b0b5c7d24c25a06e410c1ca8c251c5e30b416a8c3b868e30e679b8a95174e3aea616c2ad05620acc182824f04da47da459cc2d201a136c81b82c900560d8c00f80171c5e40ac75d8c5d0fea46944594c3387d2014a616d043185a412427985eb072a17a4617c4cd185d1c264a282b10d821c241aa4c2f980212b42bc87010ab930b68218c2f2056132434d85eb095a166c27e85cf07c630b2617d043206e136c6128c291c5d30b6288899a98530b2c0078cde984b025460bc2d50a55240e00f84ab012612c41598902981717742204c0998522d0254bc01b005507061d28a970381301e107896496b7243c81549ed93da3e9211cc2c90be64d74348823906be0cd41574aa7a49e113c5534a79907645d41e2844f08ae403408f8f2e924f14e499247a38a422dfa365cb5b0cbe2f84807807d9c4e01f425543e587ca249a03ecbf914f2402420f801309b6405c03e84f109e61e8c5ad84ad27ca45cc1e183c7159e260421d8435102d01f68048377202e405433090112012))) (q (ReplayFast.packedGroup 6 0x29cc82b490385aa240a376c2d50155190e3768e36852701dc383895300fa01dc14988930cb629cc82a429392a601f404a839100ee0a4c009864314f10a4e4978e331c5a192c227826d052529ee25684ab0e022eca53cd04d14e7083c4934953812a254c4878981904241424a9c09500fa01dc3838077121e24bc71888752072106c3d7492f841a249e13693c1229e2e12401d1f123cd1ece26485ed095a249c29085450e0224241fe868f08362e645bb470d895a1bc625586018a42136c8dc407d812a01dc80a86010d82404480a83972016224c5da8bcf099201f2300d01500ee1804360c707201d180680a839111262ed413684c9071212b400c870d0c120ac416a8508812b02543608077046740a4119901889c727a47d04233a066260481a40958d8201dc119809509bb123c1c2905f08cf14a43f4409584662fcc37886c10466123c1c2807708ce137404a8a07241240ec10791911f45137682c9041041e0f34272892f0272305c82e446780ee01ec3d94095907e204429484e50aa612941cc81d880f7123c1c285db233220fc408891f234a14a43008953012a01ec20ec44f08cd01ee6928d21207a0ff41ff93c50bfe107421084e309ba200c03d49538a560fcc1a8831b06f60b923d9c0772082123c1c286f389ca495a04ac91f239e025436246f1a5be08ce36082330f651bb654a8ec2825f09b422786f1025e1bbc379864712a60ffa097c44f04da156412386ed025d1bc6136917116761bc402d4a69957e16423d9d02520be29a416a826d03d61ecc8a6916f1076091c32e830507e6416a534c2b1060a09b48b8865d0a56416a521c20f1d7d28ce25685998b3212aa147d04d20a6083c5039209051d28a6211936e93db40e441d917513c327a47d346eb9e323a7454a8e10851f46447d3423380ee1b04119828f203e409c4f08076851f1bac16a83950c16405c330828f0fd22cb441c875d234a21343c4c5850f123aca4f5cb110cc24104136844f10191dde136844f0eee07aa119c0770466407c81389e1a036267e1959173072a19844bc844f1e6219b458f8eb5152a38a2119c52b04651bae375900e8f13402c7978423152a1e24713498da09e108c12789f2846708cc4c2c65b0cc24172375c38520a6108c12787e913e21bac969498184da113c1cd496992d23e723bbc7770f6525a613692290f66259e158916f178d24ae16b8f9c92070acc4924901916e408a47fcf351c5a2a5475c46c18d821c2638488208f2f108c291849b0f2d20860808fac8d8f04047d146c18d8e0b54360901510424092360c6c705aa1b0480c88b390424022360c6c10d8d21ee4c69038901b07ac5c387b30d4e2032435c42325aa1e2c40384db234a21969a184aa8d830b5403b86c11042182c80f4821849e28a2305c4230c151fbe18283f28d83401c8078f9d04da1b0491447d7a012402c27286630a56404c0f48a791c4d1f46107896706511ed6808881b20151ec63ac90088f5f093c1b44759849e02ae15682b1056602aa391c4af09b61e2a363c0770a561b1c391903320b61cde259865f0f091c8e363870980ee1c1e33188928d8f14ac36f80770d8e34fc6a190152066414482d8759050d1b1e29580770d8e1b5e45b90308d8f108c4498bb50cb6093c82782ad056617da1dcc3b922e11b161068366817f38ac80480bf20311b0690485908d7f0acc4dd460b849e182a05fc2b1041a0c1405f46b3941a17a227bc3d30aa50c4636a85fd05c60c44391892b09ee266a1a5c5fd0d821b143918a33040a24ac27b834a816b496405a468396ce176a33ecb2d10722d5c3d6883109622ca40e34675855e0ab434883050e321bda314c32b0c2b45cc2e5c4e518b915e64f9871b0836485c341456792024e5227ac01f00550b6e3aa899e8503007419c82cb09ae2eea03bc07702023e920f4c3cf125d03de0f48095a7b6225a03bc2db01ee02548218281002200ac8238077095e12ac9ca84c1016e17742b386c685b703dc822809520860a04008802b208e01dc82482db0bea240a16dd049206e3e94276904301ee411403b84ab09620b748154281a08601dc25584b1095e38bc16d844703f60b5480e80f7208a302414042db80ee410c2578095209203dc0dc90470cb640dc717904507a62b9c7d241b98be60b249ae82af125a1a4208cc223059200ac1bc81dd055e005c5d1936481ef0b3404a40b7803623fa04ac095201a01dc81b9043095612bc25881fb203a111c16a80b7208a083c2658821205502de821807709560a0404a904300ee111c16d82e105aa02dc8238119095612bc0fd901d098206e415982af060a13d4825898507d203da27ac65d09e903de48689e101ed13d682180770c2a111a07bd04300ee12ac260800f130a243402180f70c5219d20dcd04300ee12ac26080950bf202dc8238119096212bc27a83c707d206e41cf89850d7e1fbc82586c9108e197434044f5a08601dc04a844705aa403425584af03f6407405b90471142081c2608119001e0b6c17084f50cba412c4c2890d0086334407b810900aa008412b8f3689eb410c03b900d095602dc82384b10fad111e25782b1033a158205bd043012a01dc25584af03f64074258900d206e4bac81580b7072a28f43b0870711750466821809500ee12ac25781fb201a046471741fb85c629cc1584119a086) (q (ReplayFast.packedGroup 6 0x1dc81c83cd05c6113c2f483c08daf01dc1718a531c6240e42278b1f0bd31fe415682b122de0c140b18bd51e7116c632e888c86a716c482c4263849a23fa11dc2e30d86098c158802306360dcc1ba83530476086a223c04508da17a417186c3088e0ac401284db060a40a45168f328bd301dc0228abf17d616463ae859088db01dc23685e9205a41348289039079a108c19487eb22ea0bb47d345e988da17a436b903320ae40fc1e6903f00ee28cc2588a5090a32cb43ae883b173609c45ea8b7f08aa254236bc5e900ee24042f4846d00ee28cc25886d710a219843c248a989c640a22d8c89b0bb645cc1ca9041079a1dfc2d884b10d5e12ac26d918e90a33ebc52690408daf0e547d4903b20b213b49748661065622a444d91731d7e214454945e98bd2405455f90328a7314e498545e988da01dc4a485e90dad2b7632d90308bd31ae41ca85e9099a29ea534c4ed15e1240681490350cc220ec8ba84e28f630b5448e466b879e1412155cb2d22e21eb418281c705660aaa236c901008a01dc335902d2072113c2118b251c621d44133846c8cd701dc335860b206519ae0228077157e40a43d88fa109da27a43fc878b237245bc9cc84290a422e147998eb7042e12bc133802500ba19aa36bc60b0dad26364fd89e892970b543664901a02a402403b842300ee3e74805886189da1e2a052c245279a0292409c71b0cba459c422824f0c9618ca3f1c44f0b651f662278b2e808b1f640228bf28fb3011480f87d9203e406c03b86f189961bc491a47d9808a401c55f90188d2f0f34328c3c114ea1fe42588757265104162f884d705960fcc32881050d2d1ed62f884d7059631d204ac49d16a9011604a804525be29cc8a047a18cbe2752291c21117c24612069c01d099648d425582c509e6034a03ec1d712962d7a022c095008a148c03e8a788b07197479e407d80fa02542c1478988a21b2e40c83fe8b0729cc2c146bf85aa1afa2c1c0772076093c4804523a01e404480580770a460e5c22084cb0d95148e8b38757089e1f644df888107a63cbc759871f1c4d07660ec84d70fb6160c6004095812a011429180768c8b199432f905c8c5b113c0c445238c5a25a42f685230cbe191481e45238bda20ec08085228c5b09b42f68f9d2016113c14984e70f861e2c574862d0485025604a80448d5f3d045738e3888bf0cbc15840958bda01dc04a890f08bd148e1498fa288bf191481c40958bda09b48058293089e1f0c404888107f6479c759841b26b600641db86af10c101160228789012a4b7c56e86650f4101163c48af30f12025403e8077091e1ed4022852308be12cc32f8a9107ef176c24f83f714d91ed629187b5020204bc7d147b5a082417432f83bd8bb61fc440985ff16760ef49e247898f1202548148077025e40d23c4c0770f121ed4807904d08461f4481c47b58f121ed403b886b14d240ea3dac7b500ed1e2603b809500fa1e248079053049e1f8c4c64789812a1e2403e4ae7952a3b1256ad30710a11e263c48abf8c1601da3c4c077202e0e543c4865d0a46404a3c4d00b23f61fa441c916708a24694426916f0f112ade8e791e095272a5479d4a1385aa2e1a501d0410cba40f24dad053025e40e22cfd0530cba413a291c3f3059614ac50182e10209025604a8af3012a4b7c03b85230e6e167a291c6670dbe498c24d810119a6335c2914981849e2d424b3c3cd0fb11e8641c91cf2282083c8f093db06cd0a1e25987a1050d167e0808faa852709b42278292812b02542cf8a79201d167e04a80771292167c81790290f5f083c136844f13be0e043db84db233212bc29083fe8b3f01dc04a894908461ebc107824f0b3d1ebe3d7903a856f113c13682b716a125263da900890f709b422783c10b1b2aa425ac7f905aa259a04ac6df00ee025443d902d201e34bc699904f08d7108c14387f1233246041ce85d907fa12d425b846b0b1a48c243dc07d00ee252443d4953889e2c924a4c0770c1640a41278077120309b48f385090f860b548ba9349088d21ee804900b072a108c227836925aa2c943048809101e389c54a914d0eba305204ac077012a40b443d900e8c3f187c24486568fc7108c3f184b1147e4b2c38c82b3140520461278a6a8db717ac1ca875f099a165c3808c00812b01f41ca85eb0ebe125c61480948c8b09b42278b850f860a4e5cd8644812b0a9423183ef0b8230ba03ec07d094a01f4149809500ee4094810900720361b14714801307122402362c3d30ab50a4e03e8293094b2fcc80f41d989ae2e5a03ec07d03b202542cc8980851f25a409e41d980fa0a3c4a9809500ee076409e84a50d8a281c9049191083a3e8a362c20f2281129682e904120b213944a48fae827b17c400e84d705020ce416589b5027a1b6a0ecc28f0cc6254c03e809500ee076456e8529107e20443628e2d003a1292362ca1310e9129633184e512ee488c25241d98cc6083456e8a070d8a1eb40e382b305aa198c41f88110a520aac18288830d5a129425881d908362e5a545c1011c2127e620d887492d318ac1f38280851f254c04a807d12d20a3c2ccc4cb0b3248d24b4c07712d2198448789ec92d317b4220905292a74b7c03e8095201e254c80888e1202e404c659896905aa27e2470c4c925d602145a288e092a7403c149c90f012901f603e89530526) (ReplayFast.packedGroup 6 0x198c2fb83a7874e40fa2fbd03b14e6402a271c0bf2071137629582cb0d221c6441244a5a03217f4819435380ee011405f8353094a17f480f901b0c5a3e7a252c077017e129426e903f0c5a3eb226ec077017e129441d91751b1e1b1a252c83b22ea41444f0903888eb02fc252438d9c621f5c79c435386a60dfe05f8bf886a7301c02d80bf2282413205fc233008a02fc2fe85dd06a60dfc813865d063e408a1bfc0450bba1104119804506a60dfc2ee90350cba0c7c818437f88ea0dfc1a98045046601dc15b85dd063e280a1bfc353008a08cc2ee90170cba0c7c8094353817e01dc02285fd08ea137460387d9203502fe03b823308ea016c05f835320be40fc32e844f20b6238434b903286a708cc05f807708ea016c3308985208223842278697206902fe03b80bf0fb240fa05fc47509c608cc02d80450bba01dc41d9175017e110445440bf907217741bf8353017e0f541098827071902fe42880be89c708cc80b90150cc2137603b8475008a17748058967180511d602d823320b201142ee807708ea197418f905488eb1f6481d43a78bfa406a1c6c67d207908ce1c6805b008a177403b823309c617f41d384dd0f5e11d2271c233008a177403b83a704c6138c220865089c7302c2ed917309c640ca26ec441205d0dfe1e685db0efe113c8b984b106fd127612684250d1508ce1c680450bba01dc305823288eb110480c43a780ee182c1c6c05b2022011403b838d200e17f4805901511262ed45e78e27103601f4804438d80ee016c80880450bba402c1c6887b17be113c1e383cd1c4e402400983b7083625ec5bd438d80ee011402d900b202240541c68bb5179e389c03e805b202201dc022900b202a0e345e78e2720120f3421184751d66097c30484430e8e2b5c355869f08c62b1492a8ae4871b17942ee88390bb620ec59691a522e60e9c4028e271e5e2a547598c03084a0e3219ac44f0f650c7e018859707e60cd442142638b2e18043184233888240a205fc5e50bed01ee8b991992699016e05f8077008a17e42fd805b204a19b480d405b80ee01142fc80bf046601ec02d903f20a2113c1e8905b0cbe27545bd89f91c6d016e1318077089e09b4406805a84c701dc05f8707207108ce3609014817f0114605807a80b709b42278b110bb6016c8b986ad249d01ee03b80450bf217ec05f8233070a098c18f85db22e601ec3cb89b51b1e137203dd01b207e410403d903884c7405c80a900f083a402a119c5fb0bf2098c11985f90bf612743219025025e417a321c49d0bf6190c4cf90268c8712743ec826d0d5227aa24ec5f90bf6179480d903f20821984503889b13aa201447f4263a00e405c80a900b12561dda05fc077008a17e405f878904c60c7e81990290bd240b2131c6df00ee17e42fd82630c861e5c32185f9063e3cfc82888050ffe203c596924f093a1d3218fc6430bf6113c41086631e7216e44ac831e9043176c59691731b1e201479c46438bf217ec80d903f20723cd43318ab284c701dc05182630bf217ec3218797a04a19b62f4901e8c8701dc0518263089e1b7c2fc88211a7e350c82886430cbe1e5a321c5f90bca275433686429043028c131844f104209b4406c6a91019208622785e513aa176c33691731b1e38c43ebca951d79098e2fc85fb0bca406c81f90390cc62754131925c8f1302fc02285f90bf601dc8039015201e402c3eb826d09ca113c509431f863e1aa635586a9154d17de44d88fe817f01dc02280bf0bee182c2fd901920520da479945f78bf6401c8058f2f06d320143c487ff269502fe02285f90bf6179403b80bf152a17dc1b4901920663e8475b82d7174d0da661483688f671ff4258870c8bef402480a900b1d663e7421288608b1b093492e43698bca2a5401480a30bf217ec2c6844f0fb21ecc212824d0ffa17dc1b4867320451ece760865b1d8516362fc85e511fe163444d4709974e093437640bf80ee02fc022458da07e196c81e40bf8bf6163405f860b20511b5e22786028ca32b748194603879e194205fc5fb10d6406405f82d51165163680490072016389c136844f079e163458f434b8bda0d2a2d9c4ed0c0514464c2905b0cba417a223c6d926560bfc156434b8daa0d2a1e8c5f109ae18ac5ce83c707a101fe2909234808b01fc22380450993093c17180aa888f01fc22380450992403c446900a8993243c5f590110eba2ffc5964229889e2f2203fc07f0452208403b86c7020210747d7422980fe111c114859920a108a603b807f088e08a44c2859913d908a603f8105088d01fe3848447008a01dc36b807f20a2224c32d85b3209d01fe2648511176a243c1149057049e132c03f84ab1c6e136c3804229921e196c82a8fab049e13b43808e3500ff49642659235121a12ac2a2822900fe13f2380caaf1879144692c890f1126405482b9167165a45bc3d68b85194e24341338a051c6d13262f8817b09924bac04285450e0213f4288868e8daf111c03b903f2072402c449865b207a17c4264817b0f6629ea2d9c7b502f5111e2d98af3088d16ce2d986d7088e011403b82e312360ac401283051052114413888cc911b0b8c48d82b11f3a009418284e7145a3cba36bc4470dae16ca379c02504ea4a1a36bc077104217a633186f28b671b1c223446d88aa16ca223c46d088e40b402286d7209a)))) (q (q (ReplayFast.packedGroup 6 0x1c5c01b806f01f202ec0ab87091d0d055e1278156830f14f425741578a9e12b425884af09b609ac15a844b12ea106c96583a105661fac156914d05aa477a07ccf350eda3ae205dcebd0eda3ce204dc10b0e2d01be037810b0e2e01be3a292df01f201843a286250aaa10dc00c87bb02ae0eac225854900de08940f3825b11b613445d485ed076a26c405d83c70a3a061c04d83c10e0609243fa82b3239e496c0e58e3280df189400c81cf02f601bc12d903d0f4238b2037c6250032073c0bd87bb089601bc81d8f35207a197c4df455581f21d14112855515e6028c030806b0726040433886ea8aab1d1436342258e8a04043548f1881f3089408580f885b7094c8f342258e2e03e607c874525bd03e6112810b044a01941c980f90e8a349c3e6860905b637ac760925b0cbe1d5216dc1011c220b6c7d540f9844a03e4085c555168e01941c9810b06322eb494d46bf97621afc955477f94ae3f8a07cc22500ca1d1431283930efe3adc75c8d2701f237aa3c1c7b727811dfe11287450efe01941c98d270f06256c71542db8cbe0b6a3c1c67115151dfe112874500ca0e4c693895b1c591dde22b8a6d01c916a6182882c844b18941128b470aaa019c2d44717968e019c2aa86250b530c643bb85a90e2d1dde955831919f605c2112c745044a20a43b6c24d0cf11d1624784148ddb136c4994127879e049a360d3d11f711aee22b885c8d5709b458891a322e110ae12991b6882b00dc1f5c103264103963db87c9100100de01b8061033600dc0728103029218941c983eb01fe105454a8fd71fea38743dd844b17a50fae31280ff082a00541f58fd6882b0e4c54a80ff00c219c470e43eb839e471a104c3eb027e10aa0f3c0610c4a079c20a84190a9204920f3c06108b6278c09283aa81cb00dc072810301fe22fc79285b51fe9039608180370292189403780e5117e3da47eb819384d61a1422b81d127a103960818037029203fc0f3826d117e018403586250d0a0f5c8b981d1024e0b2c1e483cb1e4a3fdc22b80b1078a02bc0a88193232e45c4104865b01ca13bc40e878283cf08340308625079e049c3db81e703ca22fc2dc4037806e1aac081890703d91aae01b8103120e01941c98d2701fe256c70e46858f921edc98746718c4a03e610683cf024e03de3d587b701ed02b61c98d26806f02b401b80f90ce23a3408188a31d2519c61268103266e295c4518f8881f302b407c867102061a12354c24f0cf11a16135898111463c12338c0f9015a04f408180ff11463fd207cc0ad006e03e409e85a581fe3f62187c457137d08fe218857d047d02b601b8625020602b418785a5151e19b43388e928cdb18942a780850cd919c64ad8e068b4b3a3449c8572861f00dc08180ad266e21d4218841f0afa03fc11f8f24815b040c0a48625061e02b42f68a8f0b4918068b78b848b4b110433840ad806e052407f8ea3049a02b472d87530a7b136c1c3c4571686479a187c103029218941878875083e2a3c2be8431047e19c2187c03701fe1c24751423f8a9e02143a9890503df16943a24131849e46da01bc03703de05240818131047e381c7048de7080e083c1e6824d09621f3a098c14903de00dc0818131047f03fc1c3830e8263040c09880ff0ea6101c26d84b105ba387a098ce77027a37ca01bc037029207bc08180ff1bf208341c385731d2500de0a481ef01fe18941c9814302621d8401b8de90c023882098c1490c4a050c11f8037841a0f3c4ff87ff0fe60f041cf839d089612c420d84151252000c29e890d0e9e2e3c098811b006e0acc3b687a7112d0e1e3a9840709b612c4491423f829207bc081823f0c4a1aa41c345b789b61a7a1c3cdf31cf639e412685b6847f19c4266840683df052408181ef070e153c31284af095a03fc26d84b105ba3aac7938597049a08fa1c3c0ff061f29cc7fa42b5970e0f1416a87f5070e0ab20f7c10303de0e4c312875f0ec21a142a78a990b8612bc0cd840714c613c400180050d7621f418782ad056a04245a7838314a91a165a680ff1e4a19e6376863883df040c0a4862501fe19e4792854f0ea6066c2038003000a143434280ef0e1e1c5c18782b50d56111c0f746ab8d1a0f5a33cc1490c4a19e4354c54f0ea6136c342869f81de1a5e38b867d860a28b233cc103029219c6135845707ae201415987ff10c62cb427183c50c8e1a9c784466d837e1a1447b41ef83de015602a8c8f0c45052608181488c87005433c406f803210dc3dd81570bda01bc1db41cf839e190a328c019039d190e2ee8891003210dc3dd806f02ad073e03085dd112247bc3dd81cf13cd05260a484a48c030954271925d0ce619c4485414983ca153c483819b080e22fc4ca85c504be079413e8abd028622541eb8a0f021e05244e145b5841e2ce2271c24d09bb200c0e444a581fe3f8211fc26b037e1c54182823f0f861f048a691cf27ba477a09ec24d0b6904e610783d3136e4f6c09c4095889e2cea02dc353017e016c022807709c6137404a844f0cc6197c09e90230bfa416a09ec13d0bfa2fca09ec6630c0204f44a684a48c0340842fe9056812b0d4c03b804500b602fc27184dd06fe197c2278601041e09b44ef8381012a1eda300d0550bef0fcc8b6852a89bb17748078a79203e17f4828865b209e04f426e902c89c70d4c02d804509c6) (q (ReplayFast.packedGroup 6 0x3f0220ac0df0e921b421fbc53b26490ef622a86e2873f213c596418580be16f40c2853b0e390ade1e68c1082934f04425929280e70f1c554403b80e600dc0ab803a80a33c14875871f1ced00ee028803b029200dc1cf82b71e0a01741de90eb09aa39dc35f8138877b00ec02882b71b96373401b911b0dbe03fc02d8bb1059611ac897439f80a200ec0a48037056e446c1cf90eb072200742b9806f01fe008494d805a873f03fc02d80630a810ade01b80ff0779055e201813981fe016a039c2b700e600ec0a48037073e262c3d783951d4e2a5470d813902ae136c3f884ab0962132c4d78fd4873f01ec7f642b780e6014401d8149006e3fac7fa820f0ae63aa402e82b71fae13544978e1c80e729cc01d8fe280a3040402880730076052401b810300b6018c26a86bf1c3d01461cf805100e700dc1fb40518076052401b8eab0206016c5d892ab0d7e0acc16a8e1f1142008454a800d01ce081c61880510ac64b3449a813f00e50e7e01b839f07ef040c1dec05b1762240c955439f873e00ec20a8fd8873f0ef401b83f7041e3f541e6815722e61fc41e1839f0926288a1fbc03b006e3fb21dec3bd006e052401d83910d0a3a9454a83f71c311a16126877e8ce3018c26a4651a2ce20e48b791cf14310f8e3838fe6877b3f4c1de8651082a123c01d814907c62ec415982cb1d4a38647f186930ac6083c5424415884a138420a87f125c5194601b83f78d7e0efa1dec0371fbd03e6227838c807703e4201814901f200ec1de92ab05aa2ec4159831900c6065426a86bf04da138c2848df30492280405c895e877b00ec01b80f90292018c26a8bb125560acc16a83bd137631042a6844f094233c21dec6bf0ca101b632f862c807700ec07c806d077a1afc72d43bd81f21afc143c1011c2d01b601d80f9006e01b435f81430dbe39bc62c8c5517620b2c2358e7880db01b435f80f880db03e4338828717620b2c080806d1c42197c1fb83bc850f03e40a186df17620b2c6258e6b189a0a1a338c0370ca3040470d460985662ec22b1c00f00c605f45bc454d889e09b45c3449b80c615340d0816a871b20ec59d9175093e0f12036d19d0936128c8d7403b829203e45d892ab00760e3400782cb00da2bd451085630c122124773460981f24aac16a8bb10566050c36f88a1040e1824649846b1e0d18260808ead0cbe12cc3c08c0d16ad15061268319084a1822104c65f09662a42036c00f1762018c966817d0412039c2a0854d128e49b404c805300da1942304c41509c214843b9934f02dd0e3607c92ab05aa2ec4159814900c600dc0078609071a3bec966817d0412039c45085410a9a026410380530ca3120c618438d97624aac16a82b31142081c1c692cd041230c42a0854d1865182607c8563a5560b545d3455582023f520c3c1011fbd03e607c85ed088203e41f1803700b6155407f85ed1fd6113c342818722e6106c1e083c72571061e0c392d48aab0f8c01b84a500b513863e487ab143113760a5807881f3138407c84dd00f7113c03d868489c300dc02d80ff0aaa13821c0d1730fe20e0462e40f7841a03da2aac03700b6052407c80ff072a2a543848ea681f300dc02d83e3150600dc02d83e309ba03e42a4c685089e108c74a44dd89ba00dc02d892f01fe38622a2c70f13061c5226ec4dd006e4cc402d44dd806e016c26e83e3029203fc2528395152a1274752453d8ede1f0224ec49d264e105226ec03700b6137407f84e1849e02ac16a93a5041a386a0bac1750275137601b814907c643f41ca8a950e123bba26ac39122b910566298807101e473c3ae8a1887c700dc1dfc10300b50eb658193591bcd0eae29087bc871b040475343878a9a33ea19fc24f0ac50be68b993e2856b0eb433189fa83eb04ac0fa423fa3ea2e120a4c0370292016c5d882b3049e13720a4c03702921aa415a823f05f20e1c36b80ff1e3e0cfc79343879f0222247b3833f91d604e217cc23f056a1aa40a4833f05f10e0626d9391135d0cfe48786d7266d0be6354803705f108fe01b81490d520ad417c833f0a720e0407f8f271bf23c7c0ab84cb246a46642908545047e0ff21c0c0ff11123c9a19fc90f266e21ac17c43398b2e18c435c83f30596138217cc0ff1e450ad63548936847f0f9498e422589b622620f3c4d5055d05ee19c87b50a5618ac17c817a839f113c42f8684830f46643424149820605243724157841e1eac3db896282930cfc01b810301f2114413580e503a24664058815307fd042e2fc899c81f303fc7f5406f83ca08345cf403780de241c085806f006e066c0338f2f00de066c0338037201601bc2a780f8827b03fc7dd410b806e2734037854f029203e625784db0eed02ee2f683e3135501be05d803700de1054085900e817700dc03784150e2e403a01bc0bb021602ec48380bb006e01bc31280f9205a40e409e8ebd03ce10dc3dd8651163a112c8e38e3117a6413209ec573041a096c71840f9806e01bc05d806501460e4c38490390ce20e3205dc0bb117e00dc03786a90e2e3ce205dc71700de00dc05d862501f204f44518f32827b153c31283f504d604f475b84af095a066c11f84db0a1a000c455897511ea112c1df8a43070104f62a7824d030e228c81440f99d7a3ce4816824d04d604f48268a8f207241445d3838708ae1ab44028be48177) (ReplayFast.packedGroup 6 0x1d3c2a180c10186490c46284fc8033018400c436f82023f021b1cc2721290bee15986c90cfd0b7694c908084e72a5471f4211a116075e0808fb6838304047df413da14a0c2480a40ad815a03fc41e8fc0815b2264809407d874a01f4056907f027a040c03b413da11a04f483983cd04da070484986650f1a3eda0e0d2ab05aa3edc27388868313115c0c4413da11a04f472081c103ae19c47a441d788ae06247db41c18cbe1994847817b212504f61e989d90f6e45cc5868fb6815b01f409e8c27027a01f495e813d074a0e4c03e81c1015a217c13940ad84b602b20e0c26d006e07040eb8e4a838307048b3918522de08444dc8e26838300dc33281498206405a09ec3a500fa052401b813d213d05260a4803721121994596920913b238fc0e08f4718420d6a0e0c6651565052616e814900ce0e4c693803703820bec3c691850422384a17dce3d07a627643db9173161a3eca0e0c26d0cca41f472581c113b2124c1b187b685bb0524139c03704e604f47a942738eee201427387ff127e3eca0a4c0ad075e05220ebc3d30c1d052612d80371c9604f633286aa815b052494e407d874a04f405681d720fe423403e8f4904e641cc16e88ef1c810b7613681c113b212c43db84ab22e61bb2139c06309aa0ebc720407d8806424c22b8273174a390455a908f00fa148c83941d7827a0e940568551095a12c40eb908304da0b7448c9071038223bc71f42dd8aa200dc844826d00ce065c84385c3095a3d1c38e810f04ad075e2a884af09b612b425881d712320b743bb8f4c85bb1ddc16e8f4483af154425784db095a12c448c81d720ee23bc4918e4483af24642a884af09b612b425888ef05ba38f41e9856a815b42048459095015a3d2c0a4c45704e649ec4028862815b42540eb9075079a02b47218211029102b603380ac83af096c1d78e42827b04f430d8076827b04f499f41938cba421200cc4370032132c17d88ec827b4c8c1d2813d03ae1aec01b81931e5e405c22b8273174a389c00983890dfe404a0c9c19303ae0fb4009836f099648d45c0854308120f9456743ed87da1aee0c98065032a075e0eb813d0d764cec2918f1a8d774cec07f8f2f0a4724fc8b980e487db03fc78d88ff1c25075e0eb813c861f19844bb939316ad075e1c98065061e01941c98d2703ad0c3e69383af1c25075e07f83af1c4d064e1f681d70a4600dc0c99011213e3d3484e845704e64f940e893d11f75064e01b81931ea6405c7e0818f0d75064e0c98f1b061e3ef20c9c6ab0cba3d3c0c99012861f1974187452387da075c01b85232022427c400909c8a4700840eb80370a46389c7258e471003197441245238a4603fc10881d7006e3f048f18fbc87db200409e83ed26751bfe32e86aa87db00dc01383ed120211aa1f6c3cd112a118c1f68041091209f4136864b0dfe28bc4c3811d1e3524061e6889504da09f43558a270cba17dc66048ff88ae09cc5d24801900204f609e9010900300841d78e2701fe384a1d7c21107a605221d2d06520c62004033809b20de0e94833866511fe06548349063075e418247fd06711fe3d0c22b81891f6123fe8339069004238ec7d883d30d050ebe3c68fb0874b026c8378067072641a48318551095a12bc25884db0a1a192c5958f43074a002c47f83af0986278c20948ffa0c624ec9749060874b008471d918f0fea45cc8d293e5074a41ac0eb906091ef040c83348f5802a3c5a357c6af0b5e37da470c06303291d363a6845504e230ac5ea48db849a114a466c24d048922ce32589fc915703fc7e4456b8ad6052483b427b870609ea454c66114fd228633090f8913303fc7de4897849e04da448ced5111b1cbc1368aba910703fc43dc8ef017d21a6201876f1f65219636693db02652186484888090bf0194693485d849a19845038b190eba21a2283c50701952146129925c8ab708b48ff43d587aa156a425c25312dd209e2978882904b0c248ad482190420e6c54690f290432a3487a47a18cc21e8240ec305272920361848bd4900703fc7a0446b88d6405a400cfb101fe401a3f5c24f0faf0acc02347cf861219843d4473b97ee30dc39d46d38aa2019c36947bd8a422a8a3dad03301fe3f6a3d9c0ff1f8d1ebe32e8e728f43196c895461b81fe3eda28dc51b0c350c7e19c831e8e2b1c547cd865d1f2d1e5e87b865d21f51e268ea81e183c233fc0f147158cb61c523c0c597006228dc42147258e4a1c3e32d870e8eff136c43246f98e361be23b7c0ff017d1db622a880f10c6255c3a6475b85b20b7c35f895d00851d5620183f502711d2614e82008e8b19744284731846e0b1c9ca879106620c6a392d0050e3f197480047158cc23e62387c66120051936157864d05611c1e07f8fcc8e0709c439846ad8d5a409a375d02501fe3f3a372c6e521a6198486a46e58cba196c86b4415849a4b4a1edc41504e2136c97383da8a07005c0154239844608e225ec4bd0a051b8e02e875a80df06f4037431f8d720c7a082c17b02090cee32f8b728547177419d4297852e0a8a2cfc6450b3d1b460df87248a1f173c28746bfa4b227ba28acb171755129e2fe851486cb1a6c1b2436f872a002a0dbc4a7036d00c635c8030807706f401d41af835e0dba356c0ff1fa11a1679686cd1e55105622a8415234625c22b1c52f0a830c24551446b81fe))) (q (ReplayFast.packedGroup 6 0x13f2108c0df0bf61ec20e7c21100da073c6b08d5d20ea3ee4147844f05f2419c13680ff201e04bc84d92ab06320b541f991490a9a2aa484b87b7241213ac26f83c91436466441583ff104614ca17cc8c5213213b4211878a851f3ee48458393051e419c01b909b01fe403c0338d271e96234c40287cb212d0a3e01180ff051e403a0e7c21100da48e417c82ff118a04047d881cf1f3a296c32f86651f7a316c7e042ff820217a47df42f982020be211dc23b20dd0be617c8fb71f6200dc7e08665001e0d6c5598f1a85f304047db839302063e7416dc067014d0a4e081837e851f003c01e421180da08441fa8293051e0fac02d428f85b60a3c72142db889e0f3c58f93a10fea1fe420d8425234a45bc3ab83ff0a420b6c17c8ece85b7148408085ff0a520b6c7e042f984ca4d7c44542db97624b34917421184224c8c153c10325bd0a6e9689074852748e483a4211842201b414982a720ea390c7a5845701ae0a6a153d2390202384c78d83cf08ae09c41e080d70ff23a7c3bc877c85270e4c04d82a720ea390c7dc909b079e0b6c833807d04da135484c82930482136c09682a52292425c8a68a5e854f026c0808fb31c263f041e78665054e01f47d8826d05f23efc5508b571d3e125412042f9879e13940f48887182e3ef2153cfb3004a1b0c15342a58bf21d8436a84971176117c152835d0e8217042df83ee848317e41e188870ff20b548b782ad08be0ac44a282ff060a0c4c1208043002a05f4124822e85b70094361850521310a9e7098fc10c523efa06bc271079e2c7c0e987f904921de406b895e8537390c7678f4b079e036422b827110b10a4e7218ecf079e2a82123c0030002248415380d483af00949c34149a5564b341c392a080e73d0c0978f5280db01b40a480730de2186c05f41b7889e0ffc404914d0ab2468c8a440af836e13f42d3816a80e701b4378806d00e6243c03e407380da052403986c305c600941588f49060a23ac5164073829201b42019093212201cc4bc8f4880e70094470406d83ae0524039806d015e0706990805a815f113c3388f4b04e20b6c8338fb905ae1b2c40280e50eee1ffc407886303a2137c1e083fb0c8e02bc05884770aca04bc2ca406d83820efc227867107a201b41238f1b0eee127c365424789ce18b43bb8b0a83b345bc3ab874c8383008c22785e90d860f4414d407383ae113c0a481c11c860764833826d17be42542f68fb905ae42642fc82930f86202412383fb060a106c15892b905aa01ca16bc4ed05ae15320ecc44f1f720f4484b82db00b6076484c82e30d860ac4012830510663d2a16dc44f07a2425c00e839116ea3d2c16d88fd05c60ac484d83050cba1ea216dcfb92132076617c89e88383075c0a481c1077e113c1e8806d03b2139c316854d186a06d20eccfbd0cbe0762036cfb100da41aa14dcfbf00da4282147c1011c2508ee3bb8f528453017c3a641c183ae05241df844f07a200741c88b750bd2070447e82e3056206d4182862d1e363f04113c52917b9075e0a4908b0292075a0eccfb104da08a20c4ca490e362f5a0a4c01d029207640c48bf105c608ec3c782b1128a243c312830506aa332c26d8a2d134906260a481d9020a0fd403e85f90bda2d944878227036a06244d583c70d061022113d067201e425c400909a83b30524673801d0722019c04d8919146e07645f8836f0fee0b8c47285230bda0ac41898043044e086c14d8879078e0a3c0da834525390a3e5a681d31e95076604d814912320fd403e80bb03b206260c481b50bf20a3c1b18b2d20de3b543ae82da86c720fc41d871b108e453417d82d52292472217dc2ad05f6117a147c1011f7906d632f866521450626833909721362d342544149803a0d8c2f6844103120a3c0a48bf10bf62d940da81f307da116c4fb41b5a01e42647a583a5213505260c483630bda11040da828f0bda11040a48037177d05260a483ec88b727ec1374149829215ac26a840982063e721f6d015214a428409e852d107906d68339099006e179c84d418986c617b4220801d013602ec18181b517e20fb40f9818909ca23cc94e41899ea206247df43eda1360fb484c41b586c602ec04d85ed0882193418181f3088206d4204810110a23ec20dac67f20d902ee2f68391086e185c05d89ab0a461cac1ef845b036919fe4288ed28c9b419c84d90990bcf13547dc43ed87da3d2a1b1c3f506c601f22b5c8f7200d116e22d85e68a871b5419744d58cc213b444644099d8e3b3c74f84e511210fb622b827111a2139498c43a588ae27721b1c3a506de08ec1b1836f051e00745f8840909aa150c27286630bb620fc8b383ed22e6211c8b78625231e09bc6fe8f4f0046285c32689731a6909be22b826e8a873d44850845704e2232a26ac66522ce45bc26a897913ed135680a880d1ea1102684c900f1e96425c59f845704e21de4360436f803a2fc41c980670136029c29183030a86102426a836e8a87427484a8fbb1e9a197c0c444d58812199426a452380ce00741c9843702fa1cac3ca80fb0f76122c2ef92b889ab4a7422b82711519119622b8ae288133d2c721845704e20f4c60843ed8bb623cc8b98f53231e096c725423b85c617f4361823b055a0ac400280250c4a276c1d7c0bd0e161ce420c8ad108c90e9600c89190996007491a84ab1702) (q (ReplayFast.packedGroup 6 0x84410f8ee321c2438c7e984e910c908461aa866502023f6c272821086ab398c87d84f721e9028e01280630726349c17c86c306aa028c13a80e103e60d741cf8a6e86bb0e7c08081e99bd23abc0f48eac840b0404712900503d2400a051c35517e2009403183931a4e0be436181430402081410382d501460da41ae8ea51dee13a4366436986ba04041a6c34d1d5d0d76332935881470094051835d043e0e7c77c435d86ba23d43578363879e154a1aeca890f4e45d40808e250b9640121aac06305f200940ca835504ce2c141ae884881c30fcc070852a86bb19948ab4355804a018c0ca8b05251e009410282d5004a1b0c031819502023f6c1a6c4e50d990be603180250b5e00540be85e5128e247451b82d9008609d43a4822e85af00cc94c42ab80664202152c1011fd10a3e54a805d01ce003446c809712820a3a131c44f115109067f590e5223e29a488d4203840a080c1338207055508ee1a6883a84533f8c28a8ea51c32084c9ac40e185b2038210fc6630cca4462108cea310ca3f720fdcff50d8a38720fac36503f2197489c41d78bf61bca0e7c51b0c3906ee2f884cf076506de0118a1681a7034c2cc41998cc2025209ec65d012902b632e806c814319843ec4091879e10949d0407b8bf21872039c0050d8501b61e78876806701b40e78033014201cc22783f5080602fc03d886b1f6641847a2827110664f44182877905621fe417189f520f501ce0508033039e01b43868091015a01cc1b485b1099a41aa048c44f027a09c40cc81b7118a0b8c1588305145a0c040958090836f06640db83db04c6428432e87d8836f09c422783f51f8242944fa84ed0ff2458c3bc916f0eae10949e88ed5045202fa0ccc2710e1a113c1fa8fb320fa035c07f907b017e1b0c50e82e3000a0ac41828bdd0602043c1d5413d9e8a3c6c09e88c50dae37f209ecf531ea204b6330898c8243054c0a88bdc815b41bc11d9305036d028601981cf00da02b40908395152a0fd420180bf01420fd420180bf089e03fc3868e9f09621ff2090c395152a0484096813d07ea220a09ecfb11d3e06dc21285210e4504b6090807b20c104861ca8a9506ba04841ae83f51106113c7e08e9f1f7e109496a929510123eec5cd8a810ea1048622783f520fa41ec454887a815b02b41fa8403017e03fc0488fb2815b02b4090844f07ea098c04880ff017e06648358e47027a09b41e78bdf27422aa484e8425025a090476841998fb21b5c32e8e4a827b41ac16b90a0824341f40979060815b1c34258844f17060d7422783f51f6641f483d88a909da02fc8dc806303ae148408640918dae384a019c1cf00da087c0488fb7015a3d2422b827101fe02fc0198e410242100c8329093118a035c848412184e2115c3bb812d03e9035e27688d0806709c422b83cf163e2d2c3fa811d0ed600cc06b80d91d9902b60ab8883212639041e780ad20ca01f413684d5212204f426d8120827b424c1ca84ab054a12c41e8908e82430f0c25a8886815b00941ae90910cc213b462e8af10ff6423443882108123087c0e78091037602b4312854f0ea6136c1f589d0815b02440e7821f027a06ec23589d104e202b407f82f909b613b425784ab202a07ec13e807d200e066412b8cb514620424090898885f309c422b877711a2401c4629014815b09c422b846b1f3a0be418484db060212ac0a984cd015906ee03382610376154420184ad095e12c426d83631ea60dfc33092e90cba3d441e383cd1e9e3d3436a87e1090a104a17ccfc11e36115c138877711a23ec44628fbe827b024410f81cf06aa0be409e86250a9e1d4c26d838711ae0fae516830515720ac21c3ce131f3a3c6c1e7845704e228b40a88b4a827b00141aa846b070e04f446b845704e203fc71383cf02562d2a09ec8d708ae09c4516877701fe234409e86c3200d0be61aa819b08d60be41c388d708ae09c407f8e27079e2c7c5a587ff025620145169007060a2be21c3ce131f3a3c6c22b880d16622c7a1aac0670aa212b425784b109b60d541b1ca2d060a1cd41584355924637f2048c1cf01220c3e1ca885e812301b40e7821f0122241c235835506ba01f4187836301fe389c80383cf04da0e1c26d84ab033212c480983d18cba2d5a1c3c3cf0bf23174443917305aa4f9422f86d520250d8e25684af0962136c07f89231c4d0c3e7ce830f061214847d885f7107a3ef21aec0250d850d5648382f988d60d5407f82f886ab3e747df83090f7a0c3e25684af0962136c1ae409180ca0e546938551095e136c256850d0962241c032835506ba02441b185c306fe197497483cf09760c3c723437f907220ec8d2917506df0e841e2841b0896104a1b1c9231c9102462a884af09b612b428680650d36135410b8345015e104c048841b17e2229c71d435d9246384a1aac9231c950d162a884ad095e143427e85a3122d0c3e2a881bb04c201941fb86d513c6014c20984830909043625684af021a130405742ff89b6290217cce27202a0f3c187428f86660c6a10fc1cf00da41cc7d982f91e8a241c147907d20c2135407f907b201215442e1890720fa03fc8048551095a12bc28680650f3e165c02989e320f2104c32e925d0866087a17cc0ff2012154425784db145a0c140b6428f9f6601940128bf10d8603fc8048551002a12b425789150982) (ReplayFast.packedGroup 6 0xa9a23bc609047d0a9e1538fe1016b09c407f80b5047d0a9e0808103054e23f402d446ba51e436a234c09b147507ee04d81fb0897026c20ac1030d8d10263f9887287ff446c174c45713890b6e12a8acc83b31de40ec421987260b6a0e2c24f08ae09c44e28c0503a61f0c3e083cb22ea480c5cd91cf078a02c423286470392071409585930c9e1a9c17484ef04321efc40f43ed89b605421f5c4c30a9e1d4c0f784bc87c7115c34c43d1849a24c21c6c1ed07190ece228838c87573e5420e8f88874f1b147c4439f8daa1a3c3ed810684df09bc7f84387a60a495a099c7a9026602541828c691dcd0e164fd836286ff0c24052415184e2115c51683c502a248f21b4c77309b900be1278c0503a60da43e0802f0f490da622b827113a630121b1c457163d0d761aa82131f023e4c4f48f2686ab38146fc89e91c190d4e290871c869b12c4162431da22e2f0c87142ff82d6184c38e42ed8a3a0fc2168c78f1f110aae21782aa857f093c596884b1b221eb47478423194e017c7b28e0307221fda155c27111650a5e8268ba11c610a3e1278452840b17ec102424b88aa3dd2120c2d108d1084625782ff095908161ca927e83fb241c0244147804a4d52076d2ad0fcd02d61598bb100b5012601286c303fa0aac02481472216093c10290fd116e442405a81d7220e192c10890db08462b043518ac91cce0f1c10380ed27d908460fe804921fa0094361910b116e05ec8844205813607ee2529038828f009436181fd055601240a38205223e113c0fd88611e120be409c4205804a1b0c04d897c828f07f401286c305560a3c0fd8147040a0844120865b0752447440d912e8483012462d81388423224c1204205828e13b49cd82050cb6084488e8f0708521e2a108c17b0091081601280490bb645cc17683c70c560c720a3c4ed051e012492c8025013601941a681470cb6081450b8211016a0ea47838747225d08460128275057d081632d8049040a0ea473c8733225d0816032809b0c4a00943619259016a09d4102829716c2177464d80e90421051e024828f028e2a6c35f414780ca026c312802524b209d414b8b61049603a40a3434d803a2fc20fdc1fd05560a3c0fd834d1fea3fac40d8fd6869b4e6c7f58ea9089e21820fdc1fd05560a3c5f8800f03f50a3e012804924b217ec0eb891d05b20a3a1a3c65b10fd0b5e0808fe68537198c32f911483fb01240fe829b068e009436182d6868f198c01286c30cbe445405a81e50136081408183a685af0404153c3e31fbd0a6e43f82d684970094361925919362d84076875a83fb0b5c02481fd04960a6c153431d849e1b0c92c8b2d14ce1eb43ae830504860ac415782670566070c10382010bc6273c3ad42a7804a1b0c43f865f0202400214dc4e5077e198c59687ad107e21c4012925925562ec418c82d505b20acc35a81c70e5a081c01685e3040209d4147c90d0085092e01286c301360a3c43f865f0206416a0fec04905ae07f414d80250d8602d40eb82750f9a0efc1278bb100c60acc0e482a70896033c076824a854f1eac8cc87a722ea2c4c7f885d91fb5092e080824a8537012433182cb1762040c1a9428f8cc621fa125cffd0d8a388a114c24f0c6d07f602480b5040a1774032809b0c4a009436181d704ea496414b8b6103fa03a40bd821185960fcc3488705082d0816032809b04ea009414b82008223202c08892d48407113c44040f983da03e20fcc5d923322cca0f6c4a1094646e20e0c6931fa5051e07085db024e37cc1258e7681c3396c36290ea8147198c87d4049814603840f6805b0382210401286c3063a01249aa85e5123a13ec16c82df0e7a07e40a390fc83f300949aa8015061214bc14788d905520c6c0f4c3330d9d051e88f8feb0e5e13b446e404986121b0c0a38ef1009207a4885414786121b0c0fc8203028e2332101c2631e11051e3e49199028d07e63618efb177210520e0c0a301c207040f6c0e101460aac012839326aa07e401286c303da03fc28a41ed8ca207b20fcc6c3070a194475e40e181c2028c1df40e181c2028c0128bf1002a003c15381f90206199410186511d71080e33286c30ca2176c76186151bd507e601286c317e2003c0818e3920820d8c82f40e1814603841df415d82023fc2070c02501460e4c5f8806525ba00740078b1501c2040c0ae41e9919a4f3437d415d8cca1b0c71590291d6e40cc12684e50e0240bc2fd894b040503860518bf1003a0a6a051c2f9004a1b0c05181e9040a0384886910b10ba3bc2070c0250d860be40ae821104520d1c32886610cba07e473d83f301c20c140eb81ab042644c21a3cdf30cd63c22114c6c31d5214543284211804a3fec73e8f0b22720f3c12684ed07861c043ff91330bf6213a102c0a3055507a605182f9004a018c0ca86c320ea43c4773885d21dd028e01286c305f20b5c05181e9040a087c08086511d49081617c80250d86081408086650ca21f8c753420582023fcc28a8bb71d61057603180251a4e17940ae891d146e0d1a0f4c0a3004a018c0ca928f004a018c0ca86c3160a04047ea841d1fb5028e16b82f9004a1b0c03181950726349c05185fb042207a4080822883d3018c1c98d2705f2009436182050202199432881e9182e0d32102c0630726349c17c80250d8608141f983050202145420a8eb08423))))) (q (q (q (ReplayFast.packedGroup 6 0x3843cd4133a52e028e09980f9026607c405180e102b904ce070817b020204cc17182131fd105ee070838d0267028c16b40e1826603847ba817b1f1a17f4171855f005e0e5c36188c5055a00140008e0705660f3c37e88fd08be1b242eb86111f121b540e387c51d2505ee07081331e4a04cc0708f75005e13b40bd8f8f0cc214143668af1079e0b547c48a531c0d05ee04d893c826703840178133043e05ec7fc88c5052d086632e8ff682f705ec10c85fb06b9086610c865b1fee30741ae42198ca20e1410c421f81c204cc7f0421989523872099c0e1005e04cc10f82d10622115c13881f7056a07d410c83f31cf60c141b18b3117a90c460fb80ff0b3e239482842d18136115c13880ff20a20ad617182d0843f087c38b826f89da07dc51687ef06c9087e27681f701fe28b432d830507e6413a099c0e10266087c264910a844f0c143b3421f854e44320fdc5fd221504ce070809b0929038601780e1026607ec10f85fd05c6117c17186c9055a0acc462833b02021b246fc8f290c221b54793421f81c200bc09981fb02023cac1d7883b22ea139462e83d90d0a37e45b78f2683f707ec0f8c2e305620c140f841fb82021454147413381c2026c09982e305620c1441481f1945a12843d4413381c20c4404d8101020612f47d640e181c204cc94b41c7960205f445e816b0a7e1362099c2e305620c1422581011fd209c4332917081c34a5c10f809b0202264c051c663051d00be0fd802f01c23da4051813305c60e9c7eb4133a1de07c48778fd721ca03fc02d831917620fcc15983a902650386017849f01c2028c01782e3147623f415883050aaa04041138fdc81c307ec01780a302023f5415a8fda814700bc0fd80a31ed209bc0e390f11fae0b8c2fe80d721da231422f86d501c109be0e390ef03e343c433088f309da3f5a0e3c09b1351028e017849f01460b8c017846911ca0ac40f883050f51028e01781fb08d2028c080845b1fb5028e33280a2807b447c32d911c805f07ec0e3802f118a00f433d8b690046004c32a8f8d04de0a0c7bf844f1e4a13b427d8bf484df093c5b48f251f1a13b427d8afb1396097a01ec8c50cf6008c0098655072200f4141835d07fe114427d80ff00b61dec5a6825f15de09bc575403d8cf6008c009803d069603fc1aec2e91fe90d2e174904c84df13b459041239cfa197473c40ab88a20c64276812325ae45cc32d84e114023c1a017c1c703f609bc01780aa85a30ac4182835c82f709c422b839b1ff5035e32e81f68157189c06b8e070d8a0b42017c02f1efe093c05582e31f1a22dc0bd8f8a805f0a5c01782fb91fa04e20a9cbdd02a60c02017c45704e200bc09182ef8c021fe2137c1c703f609bc1dc8e071f1e1b147c485fb05de3e34171834b1f161c6c32e82fb14910bbe2f685fb0cc2288c1038f2509da141460682ee877307ec0e3826f01af0a5c06b83b385c60e9e158830508ae09c41aeca2d02560c0206bc45704e20d7406b802f805e39ea1aec02f1cf907de1388457165a07dc479426f8c4a1e3c13783a71c0d09be312878f013609bc07f8297805e3872137c271052d071e0e381fb118a19ec13783b90026008c32a810300b62fec4b9825f07a509be462867b07720d741df85db22e604041d9826e86bb19ec1f1866306ba0ba489243e3965a1eb4081805b084e2ec21dcc0230772004c01e882887a713ec0808f2b1e4e192c2728afa877323141dc43bf8cc612d21dcc013004600f433d887f0cc6040c12783e320ad0ebe33286631f350eae12788af09421c02188c09b1051071e0fd81c706220eac1dc8a8f075e189a1dcc3af02023c8c7938df9083a3cb21d7c8fd10510eae18882e3071a04041d5866503da3fca1d5c27107710e3647e83be86230b8c1c683ab0bda1b0c0008311055a0acc2fe8b6502023cb4794824f0cca247c41b85788757040479386c51bf10e362fe838d0bda2d9417183aa871b0b8c1c683ab820209c41dc8665005e38921c6c2e30bfa0e4431289db0d66001415683af0561071e0fd83d3038e0e3407c8f84871b05741aec4510719071e25e84bb0cc60eac59685db077e1eb48b98bb105660d740e343d383f60f4c46f84cf0bf617b45b2828f0cca00bc74144cf8206133c25a828e899f026c0178e36896b199422b89c522790f4e0fd84cf07a604042f685fb16ca13942a983c71e5a0bbc25a92b887a707ec08083d2899f07ec25ec66308b512ee33185ed0bb646642a983c702024ae420d92d51e4512d63648484883b199445743ab875613dc707841d1c090eae1d58f8087a7154c6fc83d31e4d12a65b281b700ad07ee0fd89a689473da424fc1011e3d12662d081a8892b03fc81c421385620c14113818683f7084c2fd81fb092a0b8c24f910d21b60d2c1389109170a197424c449f842612540fd82a5251e199417185fb06960ac418281011fca2f5424cc71b0f820bee41b82fa892b07ec24a910d054e442a24ac1fb043f087c147446d8eba2e12109c21303f611b48838271118a2e84733446d854a19941474213842607ec236910d21fa0ef4885446d854a11b40c3421383f611ac10982d72215084e1098023002600f424a910d0f9e40e224ac21f08a606dc2e24213892a44348838e670cc2084c5114495843e2cb408084990b8a148c0818fa2854f198414741fb83f6) (q (ReplayFast.packedGroup 6 0x1401e80a7016a3c7c3058f22816b029c017803d000a153c20388bf0c4a085c20884b11d0a057478f40a7805e029c3b740b19f0a19847c340a7800a00f4053802f0e7e02c48b3883922de473c07f8a191e663a1c03681b71bf5029e023802e814701346fc403d800a028c01e802f1e423cac791844f116e218479488f91d09028e01e8005005e19b448c8f2d1e323cac18480a2807b0014053802f016a189c3c780d70b3200f438a87d902433e1c7c088131f050386325818881af00bc0028f731ef63df47bb85630cc20afc05f40b5805e055c053c005005e19b400c891912e6029c01780050cda2464058c8030cc2253a053d167107245bc8e78a191d0e04dc74d40858f5e39d202ad1290cba44b201ec3f711f20214975854709fa173c23184450375001601780050806035c01e80b1024204b426d84af0a4209c402a8bdd0fb2231c37786a7200901567f889791fe5001601e802f016200bc06b803d000a016c02a8457014e04a426d84ab095e12c4290919b14ea16241e48501063e04ac7f883a51fe5029e2cc815280ab00f4002805b005e035c92c80ef091e079422b805502a2136c25584b114ea0f3c0e2887e80ab02d40a888eb1fa9001601780d7007a04cc09c818d08ae054426d84ab095e12c453a83c7079a0f3c0538003000a01842078055074a0c247fe87a9040a1c7a02acfff1c4a081450f822b0b9a0152053c45702a2136c25584b114ea0f3c1ca80e1074a029a09cc139031b3eb44bc8fae8273054426d813902a73f741d28fda827312bc29092eb049e30148b791670e1e40141bf9000826749642a786250b6e1d4a095c48f0fb246bc38784211a0e342417841298b0e45d418f87251075029e0538e2281c3029c71240d7807a00bc06b80b185c602c415884db0cf9035e01e80e1025204b401784db095e148401e84030c6213b406b812b0e05035e89680d7225104b613882ef0b0d04a609c80e1807a00bc09080e109b613b43a980ff03ee417c32e863120b50386070845704e2161c51680ff03ee1fe41828aa50c8e1bbc82f83f3130904860338551095e1f9426d83dd0cfa05c2070d2590a9e189434f40b185c62ff4158407f943a129c2a8811c808f153c20388bf0c4a1d4c33687e5042e14342de804680e7017c00a817d111e1d0c057403d80e600f4305802e80e700f401780b100e63f4c7f382e305620c1403f8bdc816300f41fa802f016201cc07f80bf01c204848708a1d05c6129c1588bed0239048601e802f02662f0c3a2911481c3438c099911880e702c401e802f00e60f6c871407387b648d4039831c816300bc01e875501c23f9c0588a1c81c300f401783f508061a6c92c80ef017e02d6090845504e21c0c1808521060a12b415787130d1a06fa039c65b0f4500f60178073007a3f7c05a80e10aa2019c08e8fe681c302d47f38a1d02a63fa205ac2a71fd100f6039803d005e02d40709103220a287436185fd05c6231422f82b3094e00041588e650d920c1430890ff0daa440407f8bd50cba02fc3e0811d106e05841a6868081c302d401e802f01c2154403384ad0962047410b8413049e04b208ec129095902d6039803d005e02d434d8397023a05ee2a88067068a12bc256850d02fa02ba08ec0ff054e4102039c03d005e04747ef819b00e6153c20388bf0c4a1d4c25887e51d4a2c6c0aec24d025b106c345411d880604e40cd8073072e153c20388bf0c4a1d4c2a287e5042e14342bf80478b82112201ec03d008e04b47ef802f1fd23f9c08e8a1d02a73e8c15983090ecd04b6023803d1fbe3f4c01780191fd23a9433088da808f00f40178047143a3f7c253819a808f3f7c3368fd2807b00bc01e8047025a43648818133943a17f4171845f0996243c2208687095504b6017811d01c303fc070411d8aa2019c256811d025328742e1810f0e3904762a884ad09964382070c4c9207d011e017803d008e02d61539104812b0c2404a40478d36011c2a880670fca0f7448c817121c60c14051c66114cd0256138872f146a291c13f9240808f03fc81490410032198446d8eb8807b100c01e8047143a129c0cd876e808f43843369102807b100c34d876f0cda4cd2017c0a3007a3c9401e80a3005e03847bf80951f1e02d40968f8d05c6113c07f8f39143a231415882b31c0e0c145928047083609241328658816b00f40518f74812b00f40518f7501c23dfc04a82fb1f19025627692570cb603fc7c58c5b1e7100f609480b5023a028c070802f007a3fac7fd809500b6287446284a71c3a07643fc8362812b14bc04a865d11ca3fda01ec0a3016a00f47fc4129816a00f408e80a301c23fac2288ff905c623f402d827105620c140a940b581c2028c08e80b5007a04a41d9913901ae09c40fb91350eda1d743f78bd482530ecc88f40b581c202d2058c2b304e208fa055c0f112bd00f601e811d014603840178feb06ba17ec2288297004607e201ec11d04de028c08e80e113ea1fe43bc87f5239e03fc02d869b09f613b41418bb106320acc0e4803d08a22e5411e80b1031a0fcc055403d91e60fcc01e411d814603840ae81fb0266442c7f090fd05c6092c14188c508be0ac42eb830504e20c0408e8129131d057609980a302ba0ef4886415d8146038487e413381463f8405180ff04e211dc81c40a3814603e409940a38146) (ReplayFast.packedGroup 6 0x1040148441003217b426584ad003a00f40698a37058a05840ad82b1055e0b5415984ad0a7612ac26d859b0a420794025807d00a20f1c038899901a2099c4438e3f0c1e420a025c4db1376012c02883c700e226640688267110e17142844051876a1f7c20d848708f60ff45c980d080972494738403d8052132c00e84ad003212ac02088ef0882205c1da83c7017e17b426d85211786079401e807d009600cc027c1932111012e41d917507860224844403d803a00a42658019088212b402088ef102e0ed4255859b0aba15ec08d82b3078e143c5e185ed0b32339c36e80bf09b6148401e804b029e181c18480ff1fd1012e2ee83c30fea1fe43ff91cf22de482450c824f029204dc788403da2ce01448b783d1026e00f2020c019005211042f684cb095612b42cd801d008201a423180dd00960fc42e4848b0aba013c627404b8052132c25684ab0032010402580698b36132c00e83b51422272450480db0ab9012e020804d0052110400c84cb095617b4256859b1786007406e83e50a7615ec52281150586012c04e824904ba0dd418d82b105aa18e409086f114e63dda020c019005211042f68bc303ca0104034804d02f61aa438a4069899612ac27880688083006401484cb095611042f684ad0b3614845e1801d008214ec1f283b508360134060813107fa201c4078819239e21343ae89731432091474d86e9045104c6026813107a2083c4b08f8313e63e1a060d16710722cb48b78757239e20141fe8a191d21010626584ab095a166c2cc855d0b92010200cc029003200a448c8b81099612ac256859b003a1d3c0af80c1137a10d40ab92450769014690f805082bf0dec3a7818b05fa046a034c4cb003a009c1c7819500d2057c256404189960074255923509e213cc5638053076a14ec2bd8069022a01040ca415787c210c41da414f9df2197477a405190722adc028414990b60b5422f4131a246197489340a181fe028205dd10d0cba4422037c06f0369028610c8ffa80df199432f912a80a3474c779403d8ca23c0a014c56700a200a401e81cb00de096c05081a3026225941078f888143096c0e580a10cca197c89d85b51f31028612d813112ca083c3c9406f80de093c0e580a10cca197c88b913b1d021c0427390028143093c59687ad24b6259410780a080a300a401e805112d217b412780bb07ce21d420f825b083613440a4811d02ba09ac59c8b89040e192403d40bb92d206ec1278b2d0f5a1d7492d8e7d026e38c405d858d1be501464b485ed00a20f9c43a841f083613440c68149849e20e4426863512ca1924103807b088e188a028c24f12d20144332865f06d63a02028c24f10722cb48e7875d24b6040471281371c2202ec2c68de8805305240ab803d03960e440a78029031e083c59c815d152a19c40df859e8053093c0e58029072e2cb4098875d12ca083c899912f1f12071c35e80508397135c18182cb106a04120a7c39124c6199432f912b2276083c59c8f99152a19c478a814f0c89071e8938f81026e19c403b414982ae00f40a4806f80de249a0a4c2810292498c332865f22563a041d5913a829305240e2c6650cbe445a0a4c24f1072473c92d8e691cda3994735820f0292072a0abc96902ad06fe0df81b5029e3c1c32e8f0a837f299c9ac83091e15055e01e926302ae04720ddc92f024506d6890865d2239068e0c785b502b9052629482b30291063e897865d2265063632f86650202400a0bdc839239e093c098925b075905767c5865d1f1d055e3138a8e80ff007403f415588522962044d167011247320a9c1e10d9d05261b3883d05aa468209cc39726f504ce110823880ab1e8402a412d80ba2de2095c4030f0104a601b8232823b07cc0fa40db802a2c0206bc04920cd00160de80048093012402340a384a6036a050c1011c3d0136050804d0066420402391c911a6028a05ac2f70d9d028e05180370206016c05881011f7a3a7c32f842a8163017c0be8148814f162c91588b4814706d455940958b8a497203fc28d0c42014a039c5c30e390136023803304fa418c138804d211201cc8438033008e418c01b907f08aa0a0c54c84031f6a068c5b6900a80e700cc0269089006e41fc201833910320394805908503a2055427f404d956a234c8424047809a011c00280330996243c5e19083210a192c7da93410956100c44790890b8a0622023c005014200140518fb5009a028c03f8005210e09c4039900b031e029c83f8047000a402c44a908721121cec04a40a7a016115418f93d1210a1de459f4073a10e100c84483db20fe15441a28073095d01fe03f8005014300cc7a3407f800a028c7da82e3000a0284051908105620c1450e84a701fe402c03f811d17c641fa051c00500650286247804d800a00f601982dc805f19747bc4005899200bc0538403007a0014026817b1e420284791849d0dae028c74240a181423c82026c02f000a00f4053840302f602d405080b11f0a127436b8e99009a3832058c4ed01ae02c433083351d361b5c0268e0e81af176c41c8b2d00da495c8b991cf0eba0d5450c804d1d2102867b38f6f01423dc205ac02f000a00f4053817b1eca182c7b940a7800a00bc05380b501ae02d4053803d000a00bc78f8f211e563cb4330865100da3a140db8df881af02fc7908f2b1e46098c79640b5805e))) (q (ReplayFast.packedGroup 6 0x9ac12b82b319b2124409182490155039600a8d27045e03a409182490132106c5274031804e022401b86a9006202160ae866503e500c604480370726349c091820d0f0645cc3f88c5d135e124c5a6836a804f022401b81eb004e14ac1f986b70061009e04281eb01ee022401b802701ca06ea013c1eb011200dc013872501fe1442013c7f1010a07ac07b80150c860184044803703ca009c0dd82570566124412480f3077612c4087825081ef018404480370726349c107811b03da03dc0c941ed8702064a08dc061041e0e4c69381f70aa2058408bc3cf042102160f680850432003e295811b022e18c400783248433022401b86a9037706ec07f8f290cba3cb20c9c19301fe38d432e8e38810b022401b8551031e165c04241ed811200dc1c980651a4e083c0f581ed09c208643c1820d1bd507b6032820f0726349c04480370702064c07f87091bd507ae0c787b70f9209b48a4824f05aa11c20ddc5831e81063e3f8917300ce154425784ad09b612c41b740858f561f240728a19031d0156088812f03d60152037c17d002a099404c80f103d90156931823f0bee005401d806f00aa0e54673821f010a2a5411c825705660b0c07f849100ee09240da817d0375021601d821f00de0054042820d079e03fc03b817d0d9e0a44162423f8bee08fa08dc3f3059600c426685971186046a11fc03b00de087c11f824d0ae6083407f808500ee23bc33c8238847f3c0c32e8efe84733e0c32e8f86843f3fbc32e8ff283d7152408841af864e06ba0c7ce970cba3a6a091c1230cca197c740412f811200ca088c12f0032044404486a9009904462518089009a07941278111165a1eb490481c9132e0acc53281ea82230224026824f00763dc40f281110cc23dbc0c78f6b0bd60e7c36a85f9147a265c26284bf08be13cc53582d500a638049d283e911d1063e0448a73009904be0c78019025e087a119c5f90a8504be097846a83db097419b8570825f04bc0f68393047e2a541198665047108ce01d892f1cc507b61368065072607b454a88111cb507b67738573041a349c72d412f825e1554097825903da08cc01d83050495096612c830505620b540808ba71d45096601d824b82022ef47ee423385620b541198238847f00ec58381010ca23a8a11cc9d5050d08ce41d836722ea453410381eb1862099c1e38604825f439401d812f21e1087e0448019031e41d40449238831f0c7c0c742139df2198477b419ba10e1984844418f8336063c00c8089006e05ec355418f83360e5400c824b031e2a5401d817b007608fc2c68ee2831f092c01d8213007605ec13691b3046505ee3cb818f1141057e0af91170cc244520b0c16102f5066e0cd823900ca083e1ca84cd05961ae408b8d2711f5066e11c830f04720064044819b043e022401b81f7125e397c73188011c5507de673839526aa01942a881b5146e05f4257888b0b86010c0b584f101d2031406381250dc5066e11c80190496022401b820f0ae608340cd81f68497022410f4239811208e401d801910d108e618f8238847f1c24772812f1dd908e600c83950112087c11c8a9510f60f5c15984e31dd2200477642398032022410f82390427395c10989d4847324bc119ce59025e398a10fc03320e1083e0448def041e27547644219925e03fc0c94213a1be197487141fb856607ea107cee90cba3bb2102d3930ff907ee258817882af17d40ab41f980ba2c9a0fbc8511bdd07d616482af26ba17cc34883490e52171c48941f38cbe3e620f8c50b15d90786214883922ce4734426916f0b09063e333818e83bf197432d8f1683b31dd43ae814b80f2052c5b141798cba05e209ec52f027907465018ab2838f280c07f81bf9fd219747f241bb808603c493641b585c2056a0d1c0170bde024c15d81de8337397c32e8e628327389432e8e20831f196c3cb418d86e24a340c180e9008505ee74086611cfd058632d865d1d05057e32d865d2231056e18982b082af0e241f5840682930004001858b0852220413386e124e904c600f83888243000c0cd41158aa20842088cf710cba3db2017c02f1ef903ae735865d1cd901462f980eb00a103ce030843301e503ae075859710861334556405180360b4c0f0805081a7034c2c040c3858e0ab41578351003605f451b8461018611bc36740eb80360b3c12c81e281bb0c242978b52817f10bc05f40d398321b3a060c7b7229102fe129853d16c5027623d845c81130b1c1eb407f884a0f343b193052381012e3f89199009501c6214811080d316442c54051899a25aa025c4252626314a020c5a5205d00f638c86c92561006600c803d088217d448784cb178612ac91a8041007600cc842865b210e2b6443e916d03cd010600c803b007a11042fa92350a42132c25584db121e00740f2807d07222cb441d91cd241245d420d83b5078e0f0c0259082807b006401d8041007a159c840865f0396421201ec03d003200ec2b380412102006401d9083006e2cb4904829300760134955867105aa2d0471f404b809a02544ec8272807b006401d8567008217b484080190076013401b803d0129010600c803b0ace00ca01ec293003a19c40be849b00520a3454f80db24e601fc176402980ba10ec07540198052120401484cb003a0e4425684ab0b360064020803d152a0ec457e82c4807b) (q (ReplayFast.packedGroup 6 0x7141ca8173001a071c13c8043061a060c35281f8838f03c414a895e838b0d640ad41738bc217942dd804881bb016c860930d218d02f616082c902e602f406e82b083270b1c089c33d03260ab43c88adf05be044a0dfc02b008d06be1458316835b1e643208042825705f441a84610a3213642de853f0e3900c6018812b1eb50666018869c8257026c0818f308047008c0958199008e05ce11181ae825704ac011819902cf14d4023412b8332008c023833d02e617ec11185ef00cf073c01d856908c612241f7937706d900ee8e588570db1008e01d80310032008a01dc0470ace008e0138031008e2fbc0d68027006205cc09582d505c6008c7b58f1f0b663dba011c027006200ec17182d5035a008c7ca8f2714723e4a011c395004e00c40b9803b05c61c5441d9175035a01b40338047002229f401182df1266136c257939502ce1cc20d6c027006205cc095803b1efa3ddc0d682d505c64ecc7bd41ad97de011a0b9c03b02e60666013803082e7011c08c85f3059206b415792b106921a52095c12b105e3e2c240807282630b1c0c940739ef2250c039812b808e009c7af40739e5200ec7cc8f6d02563e441e685051f2e02247af8073143904ae0448f5f01bf088c27c407395f2011c1608f6d067a0aa40ff80a91c16289403980bd01bb07541ab821d043501ce7cb85531f1600ec38a806c80cf37e47068e0312223822018c03b1eae3d8c0188f610cc2019c02680731eaa176c03691731bfe3c74276893317b23d72039c067009a00ec7b1801f0bea04c41bb809303f63d7a033c03b1ec600c47b08661165a1d7403388971e61019e0188f6100763d8c330883b10da20e48e780670aa212bc26d824f27ba037a033cf591eae00c47b0803b1ec619841c38f591eae00c47b0803b03323d8a018cf57007600c46ff80671eaa03747af863100a2136c02680730e663d72039c07301bb00c46ff80671eaa3d5c01d80ad1ec5019e01d8f631eae2f0c48784cb1ebe3d74255865d037d00c678e80311eba07147aa80671d16003406e824f009a07440e340dd838a3d547ab80311eba03747ac83cd01fe045479840dd80763d8c21180dd13e63cc40958f5e80cf3d5c0e28f5500623d740338747044a3d62018c1c51eaa00ec7b180311d16094c78e80671eb2012c42986f900e702ac7af406784a607147aa842f00763d8c07f8f3100ce1544039817300f21dcc05140319e3a00c4166804c806307147aa80ff1e6200c43058f5883a300ec7b1865d00563d7a0e3ca871ead071600983891ebe071402685f506ee12c42fa801300763d8c04982b302f1071601d8f6300260e247af865d1eae093c26584ab107627cc26d917508360f0c1e38ace837f136c3a5403b807606ee0238403035506be19e86c305c6287410d83790562075405480bc83574de419e9259003602dc16380d308de2b7a041c64b04a610bc5be403b80763d5c0418f5511461bc47ac4083807606ac01d83f5010600ec2118f5707f6201c8d2880922ea1dfc1e241ab9eb228ac4f2403b811200ec02641938442304a0c2cfc5020242da0aecfc501fe406a0abc1012181030606090aa829f05044838046828304840ab40d3867a08dc00d8bef058e2354069412f837a07f4002411b8236433a094c0eb219d00de0448036824703fc226411b82023f4205dc1010175033e03180ce822300ec09740eb820203aa087c1011c2903de60d932d175d03ce01590ca81d702ec7e840e59156407a060c1011f8502ee081809b1f3d02d62a784af080e143427e85bd03dd02ae26685eb0db60e7a038c25500e1013e5709034804f009c355402f858a12c43c24027804e0444017804f007602ac33282a4815702ac1c9803b010a3f8446980ff1eea40e40318d27125e399a055c03b01560a9488640ab807602141f983050a560d4416a88d305961984332910b1eea43f46d58fe1092e03fc81c8063146e010c14280ab1de2005441a817d01d212c404b824f0dce28fa055c24d09c210943038be7035614243b980790a4a082c13481ae810b071405d404f81120b72017c0270222013c18f803b072e0224055815f010a00bc0df826b04ae0acc07f849119b2074412480eb00be06d451b8185006201bc673895f1612010a042c03b02be02140fb81c6810b00ec3058084815700ec0a7824d015619e401740ab8076053c24e8085049a071c03283970aa21e7c1a284af095a13c425889e317961a2a042d1050cba4402027c027011201340278085014301741074085804e003c027c089009e100c99e812880c31e7425c405580c205f42a882fe806301842a8817d00e5009e0979263025e022402a80370222009c01880a10a560fcc1a8831b06fa0dec1998331010a02ac0308643002a090444f8afe815702d4042c52b05aa0b2c1c980651a4e021400a86ce814300c40138089006e167c08180a08063009c044803703ca019c01888d30a560b2c1f98313015602d4321801502fa118441a82f70ba6134c17286cf028201bc085841b0fa23e543328f88816b234c0448037016a19943848e9a816b1c2474940ab8a560b5416580670726349c042801502fa02d423040858182022401b80850fe245cc044820d18ba26bc9d28493169902165d38df30cca37da018ca3700ce009c044803707260474673803102fa251c02180e5010a) (ReplayFast.packedGroup 6 0x13642df8cfb00a6056c02140538c8600344af80b90012036c16582650872025c26c400d8012036c25880af059601ec16182b30136001c061824904ba00bc0ac829d054214fc2d0841b09b2174428b862300de01f2004c0af059601ec06182c3057a0acc321800702fa017c00a85d3001a092412e802f06ea0a7415085d500120d6c2eb862300fa07243d68b2d0cbe014a006c17d00be00544af800d01722bfc921809786ea2daa02cc83508c20ab428c82e68073009c040402f8c86222c18680c304ba0e0c124831300be05f40b592cd015e0054017835b018e06843678419013a1d0415982cb0552178c0e489a3239e1b9441c402f91160c34061825d02b2106c1248029060a4b3402687d7015e20d425892d3048a1f243f883a1215619948594029800e02bc061817d00be00640408437013d001e014800708c205f402f82ad146e251c17b80428053001c41a84610a320fd40be805f002a00a494f84cb055e0ab40ab830505ce05ac290809680530fd4003883502b215f45d8805f0052065496e815701ce2e2c2ab4029800e0ab40ac8383106a118428c817d002a0b9c93686cf0492011401380af03320fd400382af060a106c06591ba800f05f402f82bd0586251c021815906ea106c017802902120fd40be805f002a001c2e385cf0b7e04fc28e851f00b206a4117829d054210fc31192730bba00e202cc5bf0b8e4a843934039804e030c057802f059601ec04e80390a42014c32f91cc80a7394485b86c5219100e616582b311164b349ea82a9065e0472003c029021205f400a8163015e009c15e82cb0052042401783f500724b3402f817d02d6222c154805300be05f40b5888b002a0e3c38e80070fba2e2a029c41b07ea00545fd843d0876174c0299273171a068420581990dca032c5bd403987ea00bc014817d00be005429080590b42280418280b117f603c401c809681e300a4084817d002a0e3a058c3f5005200bc02c85c10aee10fa02cc57700a6155c21d8169255500be014810905860af415980c302fa017c00a84ad128e148402182c502b20114091402985860af402f817d0052251c02181590836005406d84c70996100c25880af004e0b2c03d82b307ea030c21f80f5090649b4124829d00b201bc83790610cba00ba037d2cb21661c6c565402981b60b0c15e83f5018605f402f801501f600a400380450ef602c4096831300de010c0b980f1074649b414e805881f70b0c061857d02f20992014c0db07ea03ec0b982c3057a05f402f801517f61344014805309360684096816b0626167402180e9045e0a54068417385960b0c15e817d00be13644a385cf008610fc0ac40fb81b60b2c07d84d902e62fea04fc09f02f3056412e4173818601341fa82b30162089c09640fb815e009c06d817d00be00542e784d101f6106c06080db0b7e12c40be805f06a646ba0b4c10902fa0054154888b140215dc2d0843f19f6173c0b1c045071d05660be805f002a026414f826482af0ab423082f7106a146415780c300be490c00380450fba01bc5c58cfa825b05f402f8015111628042d085570b8e15d42bb80db013200e41c74123801a013420d824907160ff2057c0c305f2011a02ac4c102fa017c2a88055095e07dc057411782c6011a006c05f12be00e40064115803a17d4163878881bb0c2480d409189c241ba03dc7071f9a04b4048808100f641ac06e860b215d024606e90af204602445e890cb0aa242ec08b8e53008a015206ed0bb01ba02045e886f1219503767e68123025902467e69023022a435403d906b1dbe408c06e8665219642ec0ab8091215d055e270849d031e020206ec07b0ca241aa03dc0dd21963f3403d8157010228ac07f902281bb037403d41578ace42bc0ab8e5302b2254c85d41598ace108c8574157a176113c2b390af0846176440391a506522f6486841158202100c86540dd82064d14811407b97a2432c85d807b0123048c378808080f72f44865807b033242bc048808100363f3406e835b1ca5037685d90af079e03fc08a9022812342ec06e8011002e394c0488ede81bb01ec0cc8bd1219642ec22780dd217606443018e5280f7055c03d8081103a42ec5ee9305145901ee85d845721aa048c857881d17aa25c43e190d322ea2e6c1b1893f0782119472990d1078e19242f7823100f5055e5e890ca825b0404865412392320376383902281033f1c0ab831f218a3f1c07f80770806431c32e812301ba42a432e883f110a176c3f8871b216a123c6be8d79079a0f241e590c3010205e415983a1085a0abc182883d0dee163c41588230f6614c2040c0dd215219748b388450e3642d409683cf0732393c4f98249010208a4832412d8cba048e06e90a910ee42d206ec44101ba431c2fa85f120ca431432e887e81bb1b7c24784cb09021ecc06e4045800e2a52006c00d000e002a004c16f093205a2003c0450012001c47340e78012310a065c45708aa42d204ec03320c5011601383930bca0274022839502e6048a04ec02707260e540b9809d02b2430204ec39502e6009c1c880c1072a05cc04e802703320cfc026409d8306001c0048393001a039c8e280cb0b5602740c191c502fa04b20e2d0ab216e0f34864415982021132096c39100120e4c006816f025a15dc23d843e813b056404e812c83070e540b981c504f6)))) (q (q (ReplayFast.packedGroup 6 0x322045c03d00da009c045803307ea049432e916722de093c09b80e1215a246481040a1819a38a2045c033033209c4147865d0122022c3a9824f09b63014598858681170664040846d01d101b603680330112021e54b807a80db00f4013807b178642b41748005001f0284007403d804e00f403680611f9603fc064406d80da058c036807f867a0b1c08982ad046e0b7c46a406d807a018403f8f0f00da196c0078f0c80ff018401e8027017a3b72036c03d00c23c3c043806d1bea459c9198839239e009c289807f1dba00cc7888057049e1cbc4338674810f018401e916724663c3403f8f110e5e1c6c37a86f70a420c14184816d1d7d01fe030803d004e3b7452d80731df900f6030803d00fe206c0138081017a3c04543865b001e3bfa03fc061007a009c1e680a3120e2a1c108855100fe02f4525407f83be01fc0078f1480ff19840078f1280e702f403f403d863e00f41cb808b011201ec1ca812300e6115c043408b8066022c0238045150e022c05e80a7025e093c30581571ce5029e0b0824f02ad022e444807a807b022c019881b02c6222401e8080800b00140cc408b8116028e1e686890045021e13882b6807b22fc043803c81170e54091808910360494043c65d150d01861298061085e00c44f9808b010e0e845be87ed0ee245bc422927500f2162c5b188b5051211e4196834306161f543c38c0501c618f4592408784a610bc33784b7014e22d442988550ee61d7403c8b630642021a045c253085e01844f98031165a4b4c45289f10eea1d7425b872100f2162c043c177068649c2030c42f0062094c043806100f21dcc42988b50ada1f242c58b6306860c8c051808a80c3021c2178031091e02d445a885310aa1fc43ae839d16c60f2c1908060816b0fe4196842f016a0e741e580618ade018205ac42f0fe2028a043c253085e00c41d087ed0fe21dc48b7884500f2162c5b188b50686028c19680870c7500c6129842f00620e843f6877122de052a018c031085e059424784b10956136c09a80b5085e094c1e580e710aa22d409087730f922d8c183813a824305d403c40e784a6076205ac42f04a6196c9f1836925a501364838121080e00ac258868b009901fe4838121037e02d2018c03102ca01fc05e80ff200901fe01880bd0062050c035839724b2094c21780af0a7206ac48680f5016a062c12f844301cd00c60a180270dd610bc1298165004e02440a1806b072e03fc29c890d1532062c07a803108860204073807f04be0b347e54031804e241c3a983ed006105960b28309004e01ac5b187c1109a22d438d800f00f5059607f8165017a1b7c3928309105905a61b9837b06362a720b3d39b008d051e1ca814682cb01ac0074163808e01541ca935482b70b0c021415987ba17543f240bd8d860b8c50e80bd00a9055e61e87ad0811006600c9062828b1704530413f8cb642f2096c08321fd04ae28380d4825309d413b8042824b02044838090824700948c14109808a3932083c027214d03ee013938a81f3034407ac3dd034903c6831806f214e127476c40e988a21ffc4078ad481cf28540a289c681b706741ab8bdb095d03360038dec8197109410440c99dba001c81040c7885e3b6205fcbd90389024600990b30122020401e8ee1084a027c029906f0022046c85f86ad03220664228820522c5014e029803d1dc1014e04880810236004c24e90b28027046c04f8013217e0244040805303320644356409f823642fc04880811caa027c37890b2812302fc85f803d1dc204a43568261088242cc0c78090817f02fc85985f5088204a205fc03d1dc2006c163881d017d0006000818c818b197c03d40c397861b42060c1b300a902e60448080816301140b340af87e614ac0648049072a01540079355008d016602c8710813f113c07c8603219d014e029811a80bf00ac03d403d800e1ab200bc0491f61002e85886610dbe1cbc01e82531dae140c00b807b0e3620fc44286f70dea0c14184823d0a42406402f817102de0d841a088e316b2002c062827c807b42c43978661007a01ec38d883f08a6275c442819920321bdc37a8063060a14840b8819f10dd00f6397866126ba0b2416a82af060a09143e187c710da2214358803d0ded027612781bd013a02047e1938b203204048558007146e100c18f825f08864dec08390b3039a01ea04ecfc3271621fc04e90190202189485580072166003c32e807a813b3f0c9c5901902021b4c85540998112030204bc65f0cba433a03ed0b70206001c80d406f800e057202cc02500090156012804680a7132c91a84ab09b6148455540358bc626b401285f5003e496448e937927360d7c0d6402fa03e00a60038eda802b2edc76d400d9bda254c76b4009902a0332003c0af000e00e4004855100aa12b2004c009146e00a2004c007015e00e401380c302fa017c0048a0102d60c142a5800d009a00543f5812a802b190c0be805f002a0b2c41a805909a6049404c400d80be05f40b5853f013600541ad802f08c21b3c00682f70a5500be500831300be05f40b5817f002a0af40218159045e03a4460803501a1003641a8ad308c10026321817d00be0054004883508c21464006812b09b202e421c8098801b190c0be801507e601640b2802f24d9002632182bd05860b2c00480db001a257c13280b90872) (q (ReplayFast.packedGroup 6 0x8d402780fd00a203d45b0804100ca25fc10b40519232100c313404f800217b42e083df0fca121430c83b7257612340678246809b004416c803b05be0004016804703ae010c02a85fb072a00e42ef875b009a004c2e485c10fca4d5451b80f50aba00260328459001223c2009c0010cae004c311404d8002004416c802d008e075c2fd82df00aa00e42ef875b008608d401e8a37072a0044023805501ea01043b4821708ba1034025d3550255010606880d500ba023201ec5c90b821f9451b855d01ea11640d840398076010c0008035046a00e44cd861908fe123451b80f88073118c1f7847d091617049d140358c3e073a016c0010bf617bc29a82230232019a00ec5fb05620ab400cc117057602a2009c46307dd0046013806f0022004c00c802717863b6485e90a704a6031c00e8661009a42fa00eced904a60fd459684530eba06640928345026e406a00cc01307ea0044013807b1db242f4129865b1072114c8b3884d033245bc092871b026e22d480d8919020d004e0088013004e01ec0408ed9217a094c214865b0bb620e48b39199109a45bc91d82428027004c2908bc3095a12c401380811db2429c9bd825300d2100431e8b7c8027004c0138bc301023b645618305271203c2009c0110026009c09f807a8027004c0448094802702048e98ed8802300040138011015601ea008c027000200d400882cd20c500460138ed904a6243c083860b018e00e434584b1095a101c2908551217e037405240018022159c013800100222f0c00990b9221e420c05e83472221004e013800100222f0c325801d00f600641278189004e00040098010803b007410380111786000405e805502ce171401e815f24b2053c0778041005a1f04426880b0852440432d9102805b0914121830504ce00b42f1820080833bd432d8ef6807b000400881670b8a015400e8207165a1d7412182671816080200ec027000200445e1801d007a01ec32e80138026100c0ae403d978602f40b3815f029e00f432d90851dea16b4880403da10e3bdc2d69102803b00040088027178620e459691cf0eba007403d908502ce286477a401d8c9620e4418860d109a473c0d7801d003202f4843401d849e070c33b8632802300f4008801d00fe011a00ec03d028e004601e80010022008c05e801d21ba4384771825304e2065c4e090e300e6436200ec03d017a0004008802300823bcc5ae8ef704e2065c77c8073003a3bba020c03d002200040118271017a094c1558069222243fc229866100e6444a008c03d017a0004008804121ba438c8708ee3120e4364425865b015e437a020c011007a02f40008041009601444838065068a444c48a81690106094c217804f034e12c46c8880b0a6e057c42a81b905461eb43ae80590335014601e80bd000243fc8818253085e364432d80af2201012e02587c910a6109424e825316c6202c18293952105010677c890708063bbc30581ab1d95004601e80bd00020e5436f873b0022110c0208b7500c60434290853b00a212c425581450ca62684036807104261fa477740718dbe01c487f91030c9610bc3978be880e3127444d819b05e6057a036d0e121b23b8c33081e080a30004028832b140e1dcc8cc875d00da43640a48ee280db000403691b11ddd01b600082b90259014688890e101063bda020c03d017a00040288521095a12c402090e12052158c86c404180020104297812d1ddd0146028804106122a8c77b8ac32205004605e806517e20d1448a804f0a420044028d0e10a8240a2008c01115460c24020c041207500460089110809f02f43f240118dbe192c0208309009e094c2e282131dee00448b3872f1be248cc37b862f01d9013e18486df25a604dc10987c1085e213431a40419d7240fc129842f0cc2364201ec0270002041c85c864b006a3b6406382ab04a6020c31a80230962214c42a84ad00961d7401c8125026e154480d4035804e01ba00ec42312a9000601a801d0376000201ac001003a011c01e848100a202f40bd802304e2115c410401d8002010401a80bd072a00745ba8bf10b3100d60008041004a02f4061925901de00d4019804f0bba177c50681e713220b6418281290531013e2208040806b496406180bd067a007c2fa9379006a024c021821d116222e2020c001004a01b40008041007a00cc0278045017a01c487986c51cc101c6330887e809f02f4027824f00e23bac75b86610fa501c605e86510cc21ed2027c0bd068a21fc33090f31dd601c48734041800202f401e808b00660104022804f08060d1487a8eed00e243a2027c04f00820114097805b01fe3a8c7ea80711fb1010605184030081028e87a86c51cc5010602086c5119d022e000802500db064c11b4001807a01b4013808b0146029c06490ad0002049496788af02124dea000c64b072a002c38d8189199a25b412482531f86106c76b80ff230640640da80008193159c04540a78116009c01e806d0cba024424080b48147022c013803d00da066413884570146197404880a7016b100c9c640a78cba024413e8667003e17d40a083770506130c07b8093166e07c43348b348147115c13885db22ce08ec8b9916f078230141e388c904a6192c04090ad080a3b72045c033049e009c045808100da028c048840300b600f437880fa81471af409e81890c96) (ReplayFast.packedGroup 6 0x1e00580890cca003c08181011f3e04040058089000e2294750400f8016006c04484b300bd003600080890036003400780118cba03ca007c0010112003400781e10051003e00091670eae45bc0068089203e0c24413808f0c7e29da006c66508cd002e013800101ae040400b40058002002c002938d001e42aa005c00310fe00040088fc900020034000824f001603fc8cc901f039601ec04b809b04060202008c1cb018900160de824f000a004400c808108ea2cf48cc800a8033001443f86650176014a008c005001f21fc32f866500f6316c029400580023f240008005001b03fc017400b8f561f24611400590fe0004001842f037a13843f8919906520e741d08203078e12c4040800b00f6001402986650cc2432486686d50fb617e408582eb08be0b843504005800200340e58049006e000c00c800f219200441ea82e90009006600081cb009200dc00c400d8002072c0248037001a006605d90aa801b00043128003072617ac3af80370092003c866824f0136003443f83f3060a09143e187c9173600640cc85b902a21a9c0c040198006019409380188023000476d90c9038a192c16d400d8002012401b800d203d003e0008037009202ea006c09b17e5001672880450009000e0008003004e01240c240038002000c0068a70800700040078003001a004400e801f21fa10940108e6701da037c883401f8006061c00e8011001a109401080230412007a011c01d015e0044212801d001e0b1c07682090166443a00fc1bd184200ac735401d800200440018089010242dc0658086802300042b3846a801f003c32f8089010e003c05e80af0535003e0008089216e02bc00091090cb60092006c001001a003c0039038801f0074006c003001a040c007400d801a140c03580070206004439b903c801b0034000808900f9003e003807680072a5c00083f5001e007c73380232072001c7788089216e0e4c00d8b751eea036400182530bb61dcc03a833d058e0d3a008c0112051007e0448527067a10541fa800f005a17d400f82c7000e054a016c02d00624a3c1fa800f00062d5c080847280630004258803102020702018c5f523de0452016c08901be149a001c0010046000c042809b2072197c81e4003800202240168003216d00b6332800300460fd4007808920362f1404f400385920abc015800326ba140c27a85f3017a04cc08c81dd0d220cc449681f50c4a105a012c0bd2215008e081801c801f009c00780130101003e000800f009206dc010cadf0261007600084a4803300040138019003a39447338e6f0092008406f8e768043000473d80230092008427a88ad1cb5008e00080490042000427a85031cb610946f94021800239e49f1917313d2387200ec001008a007400990cd010242dc76d90ab084a008406b824d0046196c33084e100f6046c3b9919900f2314c0a68c5b203d008e5db808080430004855851300f6196c05f92ae803b0004010801d004613d400990cd01022e4403d4023800200740108049219a020410a86710cb6041403d401d800219c400e8105023900760008671008a004c0408edb203e05540484019804e007400c81010002012408f8e148033006400d835b021d007600080650726047c7288049004a467a00cc01b17e1004e0008193009100460038ee2801f00040c2400d8002159c024400b8cde19cc44e40098226034c00d81e88003000400482b1055a002c2fd80188017000448780110012008c007801100160444040831f00120ac418a8305128a0ab400085ef0576068c0218013027200342ad844f15610036007801100160444040800d0025002e000890f00120ac406d8001001608cc2b084db004e00440078081012201ec32e92568017009c048800905620c14008801d2162002c3308a6700650076007808100120ab4008801d0dca0b24018401d8022003c52d8080801f009c00482ad0022003c048801d0cba01ec16480238eb200ca00ec0111072473c00482ad056600748bf8032801f002415883050022241c3a9802309b628b2004c027002200740198009005a003c000887f0cba30a403d402d806a0fd4004801101220494312854f0ea6008c26d887d0d2d003e004800f005a00440308e1501fe0282007c011003a00cc1278009002200b401a83cf0422153c04880ad00f6074c0078198805b00b4008801d0066002404e4035805a004400e80330012009c04e8009004e020443580108063182c019402d921e000200ec2cd0001004e03d8ed70eca02d4048400d802204e4030800c801302bc00080bd009a0abc0ac830505be0b64016804703ae010c57b86bf00aa0e5401d8039003a00241158235007a01043b4845d00ca012a004c5df0002011c0eb8055017a0e5401880130b9217043f2855d26aa0022018c0010bf601541008267008e004405e8035023e016c018817b22e1013616f82d9000202f4016804703ae056a01cc0bd05b200ec000802d008e075c02a82df0bf617b433d804e806b02c402b401d817a0b6401d8001005a011c0eb805505be17ec01a822b007100460268001003a0042026c011017a000400885fb05b200b402381d7009a02c43a8822b0b8a099c057803b006a177c3ad824302be4562026c011015e000400882d9005a011c0eb805505be17ec01d804d0bda013e3c78ba9006a))) (q (ReplayFast.packedGroup 3 0x1ec32f85db25a61fc4124810303b6408417a8b71008608b47144003801a000404480030102003c0448a9700f600448d2884d230219bc5e040118f8220745b140038112020400080890006459c3ab8a5d1ca200540018089008a28a40cc400d8002022408d80010112003404d901e801f00a4000808901c9003600080891155001e0058007001a02e400d8011001e12c436f82c71416005c15782ad066626ca00bc001058e022401485a9055d004600080890021003e0008089001e2294014400f8002459c8b7801b0dbe022480f813704920b1c0f181db0bde0abc15690c906a22b6c452831b1ca23b6c3dc803f142d) (q (ReplayFast.packedGroup 2 0x400280028003001c0008048800f06f4001c0030ace002a001c0030016000405782c7002602f419e8237055a0abc16f80c1060a002418c8249023a4b4a001c0030016000404c40038016001c006800301720224075400d8016001c00080030112046c9bc801b272a02dc163802b060a0c6418a85ef055a) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41665 : (runProg 6 (evenMask 217) (s41665,get4 s41665 0) p41665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 12] [15] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 12] [63] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h55 h74 h75 h85 h89 h99 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41665 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R Z7395 u75 75),(R u65 Z19 65)⟩,⟨(R Z985 u81 81),Z5171,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1899,Z5832,Z1899,Z1899⟩,⟨Z2628,Z6738,Z2628,Z2628⟩⟩,⟨⟨Z281,Z3868,(R Z7532 u99 99),Z281⟩,⟨(R Z1199 u119 119),Z5359,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2065 112),Z6061,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2970 u50 50),Z6882,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4757,(R Z7773 u99 99),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1456 96),Z5502,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R Z6281 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3139,Z7014,Z3139,Z3139⟩⟩,⟨⟨(R u74 Z704 74),Z4965,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1651 96),Z5704,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z6422,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,Z7146,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z7417,(R u65 Z115 65)⟩,⟨Z1018,Z5222,Z1018,Z1018⟩,⟨Z1929,Z5865,Z1929,Z1929⟩,⟨Z2679,(R Z6776 u75 75),Z2679,Z2679⟩⟩,⟨⟨Z299,Z4000,Z7564,Z299⟩,⟨(R u96 Z1242 96),Z5394,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2099 9),Z6100,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3005,(R Z6919 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u9 Z516 9),Z4775,Z7802,(R u9 Z516 9)⟩,⟨(R u32 Z1522 32),Z5543,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6313 u99 99),Z2295,Z2295⟩,⟨(R u54 Z3176 54),(R (R Z7059 u75 75) u99 99),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z765,Z5058,Z765,Z765⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5739,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6568,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R Z7297 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z176,Z3773,(R Z7460 u99 99),Z176⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5263,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1972,(R Z5968 u75 75),Z1972,Z1972⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6798,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z340,Z4172,Z7605,Z340⟩,⟨(R u89 Z1338 89),Z5429,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u74 Z2166 74),(R Z6136 u99 99),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3047 u121 121),Z6943,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z4817,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1561 96),Z5573,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2331,Z6342,Z2331,Z2331⟩,⟨(R Z3261 u119 119),Z7081,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5082,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5767,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6620,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3517,(R Z7319 u75 75),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3824,Z7491,(R u65 Z227 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5309,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z2026 u99 99) u119 119),Z6024,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u49 Z2904 49),Z6846,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z377,Z4720,(R Z7739 u99 99),Z377⟩,⟨(R u89 Z1399 89),Z5476,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2200,(R Z6241 u75 75),Z2200,Z2200⟩,⟨Z3106,Z6970,Z3106,Z3106⟩⟩,⟨⟨Z654,Z4912,Z654,Z654⟩,⟨(R u96 Z1608 96),Z5624,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2347,Z6375,Z2347,Z2347⟩,⟨Z3333,Z7105,Z3333,Z3333⟩⟩,⟨⟨(R Z933 u81 81),Z5111,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1857,Z5807,Z1857,Z1857⟩,⟨(R u113 Z2509 113),Z6704,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,(R (R Z7363 u75 75) u99 99),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3663,Z7401,(R u65 Z30 65)⟩,⟨Z990,Z5189,Z990,Z990⟩,⟨Z1906,Z5837,Z1906,Z1906⟩,⟨Z2648,Z6742,Z2648,Z2648⟩⟩,⟨⟨Z286,Z3874,(R Z7538 u99 99),Z286⟩,⟨(R u32 Z1209 32),Z5369,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R Z6066 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z6887,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z501 74),Z4761,(R Z7779 u99 99),(R u74 Z501 74)⟩,⟨(R u21 Z1486 21),Z5508,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2259 48),(R Z6287 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3146,Z7020,Z3146,Z3146⟩⟩,⟨⟨(R u74 Z715 74),Z4977,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1655 96),Z5712,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,Z6444,Z2401,Z2401⟩,⟨Z3399,Z7152,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7444 u99 99),Z141⟩,⟨Z1023,Z5226,Z1023,Z1023⟩,⟨(R u54 Z1934 54),Z5871,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2748 54),Z6780,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z310,Z4052,Z7589,Z310⟩,⟨(R u89 Z1281 89),Z5408,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2130 u121 121),Z6109,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3012,(R Z6925 u75 75),Z3012,Z3012⟩⟩,⟨⟨(R u9 Z524 9),Z4779,Z7815,(R u9 Z524 9)⟩,⟨(R u32 Z1532 32),Z5555,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,Z6317,Z2312,Z2312⟩,⟨(R Z3208 u118 118),(R Z7065 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z775 u75 75),Z5063,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1752,Z5746,Z1752,Z1752⟩,⟨(R u112 Z2435 112),(R Z6574 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,(R Z7301 u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z184,Z3799,Z7466,Z184⟩,⟨Z1095,Z5277,Z1095,Z1095⟩,⟨(R Z1976 u118 118),Z5992,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2840,Z6804,Z2840,Z2840⟩⟩,⟨⟨Z345,Z4192,Z7612,Z345⟩,⟨(R u89 Z1342 89),Z5454,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2170,Z6144,Z2170,Z2170⟩,⟨Z3052,Z6949,Z3052,Z3052⟩⟩,⟨⟨Z622,Z4851,Z622,Z622⟩,⟨(R u32 Z1578 32),Z5577,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,Z6348,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7087,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5094,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1819,Z5779,Z1819,Z1819⟩,⟨(R u112 Z2478 112),Z6628,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3524,(R Z7325 u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3847,Z7495,(R Z244 u85 85)⟩,⟨(R u21 Z1159 21),Z5322,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2032 48),Z6032,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2947,(R Z6850 u99 99),Z2947,Z2947⟩⟩,⟨⟨Z382,Z4736,Z7747,Z382⟩,⟨(R u32 Z1424 32),Z5480,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,(R Z6253 u75 75),Z2205,Z2205⟩,⟨Z3112,Z6998,Z3112,Z3112⟩⟩,⟨⟨(R Z665 u73 73),Z4920,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1634 32),Z5647,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2352 48),Z6396,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,Z7130,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5140,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1863,Z5813,Z1863,Z1863⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6715 u75 75),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3632,(R (R Z7369 u75 75) u99 99),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3703,Z7405,(R u65 Z64 65)⟩,⟨Z999,Z5209,Z999,Z999⟩,⟨Z1918,Z5853,Z1918,Z1918⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6764 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z291,Z3880,Z7544,Z291⟩,⟨(R u32 Z1219 32),Z5374,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z6074,Z2084,Z2084⟩,⟨(R Z2994 u121 121),Z6893,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u74 Z505 74),Z4765,(R Z7785 u99 99),(R u74 Z505 74)⟩,⟨Z1502,Z5532,Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z6293,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u121 121),Z7026,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z738,Z5001,Z738,Z738⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5721,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),(R Z6535 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,Z7160,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3761,Z7450,Z161⟩,⟨Z1031,Z5232,Z1031,Z1031⟩,⟨Z1951,Z5914,Z1951,Z1951⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6786,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4068,Z7595,(R (R Z326 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5414,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨(R Z3021 u51 51),(R Z6931 u75 75),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z565,Z4799,Z7821,Z565⟩,⟨(R u96 Z1547 96),Z5561,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2317,Z6322,Z2317,Z2317⟩,⟨(R u55 Z3225 55),Z7069,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5067,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1757,Z5751,Z1757,Z1757⟩,⟨(R u48 Z2460 48),(R Z6580 u99 99),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3500,(R Z7307 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z188,Z3813,Z7472,Z188⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5287,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1990,Z5998,Z1990,Z1990⟩,⟨(R u54 Z2853 54),Z6811,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z350,Z4216,Z7620,Z350⟩,⟨(R u74 Z1352 74),Z5460,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2177 74),Z6168,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3077,Z6956,Z3077,Z3077⟩⟩,⟨⟨(R u9 Z630 9),Z4899,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1599 96),Z5582,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z6362,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7093,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z923,Z5100,Z923,Z923⟩,⟨Z1824,Z5787,Z1824,Z1824⟩,⟨(R u112 Z2482 112),Z6642,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3569,(R Z7331 u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z263,Z3855,(R Z7522 u99 99),Z263⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5332,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u48 Z2044 48),Z6041,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2953,Z6857,Z2953,Z2953⟩⟩,⟨⟨Z391,Z4743,Z7753,Z391⟩,⟨(R u32 Z1432 32),Z5485,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,(R (R Z6260 u75 75) u99 99),Z2218,Z2218⟩,⟨Z3121,(R Z7002 u99 99),Z3121,Z3121⟩⟩,⟨⟨(R Z670 u73 73),Z4924,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1643 96),Z5669,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6412,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,Z7136,Z3375,Z3375⟩⟩,⟨⟨Z969,Z5146,Z969,Z969⟩,⟨(R Z1869 u99 99),Z5819,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2556 113),(R Z6722 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,(R Z7375 u75 75),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3713,Z7413,(R u65 Z68 65)⟩,⟨Z1014,Z5215,Z1014,Z1014⟩,⟨Z1923,Z5861,Z1923,Z1923⟩,⟨Z2675,(R (R Z6770 u75 75) u99 99),Z2675,Z2675⟩⟩,⟨⟨Z295,Z3980,Z7550,Z295⟩,⟨(R u96 Z1235 96),Z5386,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2090 9),Z6090,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2998,Z6899,Z2998,Z2998⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4770,(R Z7796 u99 99),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u89 Z1511 89),Z5538,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),Z6300,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R Z7053 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z746,Z5028,Z746,Z746⟩,⟨Z1723,Z5728,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z6542,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3455,Z7171,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z172,Z3765,(R Z7454 u99 99),Z172⟩,⟨Z1040,Z5257,Z1040,Z1040⟩,⟨Z1959,Z5946,Z1959,Z1959⟩,⟨(R u55 Z2795 55),Z6792,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z331,Z4124,(R Z7599 u99 99),Z331⟩,⟨(R Z1333 u10 10),Z5422,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2159 u10 10),Z6130,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3035,(R Z6937 u99 99),Z3035,Z3035⟩⟩,⟨⟨Z590,Z4805,Z7832,Z590⟩,⟨(R u96 Z1557 96),Z5565,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6326,Z2327,Z2327⟩,⟨Z3249,Z7075,Z3249,Z3249⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5071,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1762,Z5759,Z1762,Z1762⟩,⟨(R u48 Z2469 48),(R Z6600 u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3506,(R Z7313 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z192,Z3820,Z7478,Z192⟩,⟨Z1138,Z5303,Z1138,Z1138⟩,⟨Z2007,Z6003,Z2007,Z2007⟩,⟨(R Z2892 u118 118),Z6840,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z354,Z4536,(R Z7733 u99 99),Z354⟩,⟨(R u89 Z1388 89),Z5468,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2183,(R Z6236 u75 75),Z2183,Z2183⟩,⟨Z3101,(R Z6962 u99 99),Z3101,Z3101⟩⟩,⟨⟨Z647,Z4906,Z647,Z647⟩,⟨(R u96 Z1603 96),Z5586,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z6370,Z2343,Z2343⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨Z929,Z5106,Z929,Z929⟩,⟨Z1840,Z5793,Z1840,Z1840⟩,⟨(R u112 Z2487 112),Z6652,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3613,(R Z7356 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3861,Z7528,(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1195 u85 85),Z5337,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),Z6046,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z6866,Z2962,Z2962⟩⟩,⟨⟨Z403,Z4751,Z7767,Z403⟩,⟨(R u96 Z1446 96),Z5492,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),(R Z6266 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3130 u53 53),(R Z7008 u99 99),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z695,Z4957,Z695,Z695⟩,⟨(R u96 Z1647 96),Z5684,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z6417,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,(R Z7142 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z979,Z5157,Z979,Z979⟩,⟨(R (R Z1892 u33 33) u53 53),Z5826,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2603 113),(R Z6732 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3645,(R Z7381 u75 75),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7396 u75 75),(R u65 Z20 65)⟩,⟨(R Z986 u81 81),Z5179,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1900,Z5833,Z1900,Z1900⟩,⟨Z2645,(R Z6739 u99 99),Z2645,Z2645⟩⟩,⟨⟨Z282,Z3869,(R Z7533 u99 99),Z282⟩,⟨(R (R Z1200 u85 85) u119 119),Z5360,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2067 112),Z6062,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2971 u50 50),Z6883,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4758,(R Z7774 u99 99),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1458 96),Z5503,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R Z6282 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3140,Z7015,Z3140,Z3140⟩⟩,⟨⟨Z705,Z4967,Z705,Z705⟩,⟨(R u96 Z1652 96),Z5706,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z6424,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3394,Z7149,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7420,(R u65 Z117 65)⟩,⟨Z1019,Z5223,Z1019,Z1019⟩,⟨(R u54 Z1930 54),Z5868,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2680,(R Z6777 u75 75),Z2680,Z2680⟩⟩,⟨⟨Z300,Z4024,Z7565,Z300⟩,⟨(R u96 Z1244 96),Z5404,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2102 9),(R Z6105 u75 75),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3006,(R Z6922 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z518,Z4776,Z7805,Z518⟩,⟨(R u32 Z1523 32),Z5547,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R Z6314 u99 99),Z2300,Z2300⟩,⟨Z3181,(R Z7060 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R Z771 u75 75),Z5059,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1749,Z5742,Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R Z6570 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R (R Z7298 u75 75) u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z177,Z3774,Z7461,Z177⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5264,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1973 u118 118),Z5970,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6799,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z341,Z4176,Z7606,Z341⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5430,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2167,Z6138,Z2167,Z2167⟩,⟨(R Z3048 u121 121),Z6944,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z618,Z4818,Z618,Z618⟩,⟨(R u32 Z1574 32),Z5574,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,Z6343,Z2332,Z2332⟩,⟨(R Z3262 u119 119),Z7082,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5088,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5775,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6622,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3519,(R Z7322 u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3825,(R Z7492 u99 99),(R u65 Z231 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5312,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z2027 u119 119),Z6028,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u49 Z2907 49),Z6847,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z378,Z4732,(R Z7740 u99 99),Z378⟩,⟨(R u89 Z1401 89),Z5477,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2201,(R Z6242 u75 75),Z2201,Z2201⟩,⟨Z3108,(R Z6992 u99 99),Z3108,Z3108⟩⟩,⟨⟨Z658,Z4913,Z658,Z658⟩,⟨(R u32 Z1627 32),Z5628,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6376,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,Z7106,Z3335,Z3335⟩⟩,⟨⟨(R Z934 u81 81),Z5114,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1858,Z5809,Z1858,Z1858⟩,⟨(R u113 Z2511 113),Z6708,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,(R (R Z7364 u75 75) u99 99),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3665,(R Z7402 u99 99),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z991,Z5192,Z991,Z991⟩,⟨Z1911,Z5847,Z1911,Z1911⟩,⟨(R (R Z2649 u50 50) u51 51),Z6745,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z287,Z3875,Z7539,Z287⟩,⟨(R u32 Z1212 32),Z5370,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),(R Z6068 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2990,Z6888,Z2990,Z2990⟩⟩,⟨⟨(R u74 Z502 74),Z4762,(R Z7780 u99 99),(R u74 Z502 74)⟩,⟨(R Z1489 u25 25),Z5524,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2261 48),(R Z6288 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,Z7021,Z3147,Z3147⟩⟩,⟨⟨Z721,Z4978,Z721,Z721⟩,⟨(R u96 Z1656 96),Z5713,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z6446,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,Z7155,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3758,Z7445,Z158⟩,⟨Z1025,Z5227,Z1025,Z1025⟩,⟨(R u54 Z1936 54),Z5872,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2749 54),Z6783,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z320,Z4056,Z7590,Z320⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5409,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6110,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3015,(R Z6926 u75 75),Z3015,Z3015⟩⟩,⟨⟨(R u9 Z525 9),Z4780,Z7816,(R u9 Z525 9)⟩,⟨(R u32 Z1534 32),Z5557,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6318,Z2313,Z2313⟩,⟨(R Z3210 u118 118),(R Z7066 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z777,Z5064,Z777,Z777⟩,⟨Z1753,Z5747,Z1753,Z1753⟩,⟨(R u112 Z2436 112),(R Z6575 u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3495,(R Z7304 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z185,Z3800,Z7467,Z185⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5279,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1977,(R Z5993 u99 99),Z1977,Z1977⟩,⟨(R u55 (R u54 Z2841 54) 55),Z6805,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z347,Z4196,Z7615,Z347⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5455,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u74 Z2171 74),Z6148,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3054,(R Z6950 u99 99),Z3054,Z3054⟩⟩,⟨⟨(R u9 Z624 9),Z4859,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1580 32),Z5579,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,Z6349,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7088,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5096,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1820,Z5783,Z1820,Z1820⟩,⟨(R u112 Z2479 112),Z6629,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3525,(R Z7326 u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z247,Z3850,Z7498,Z247⟩,⟨(R u21 Z1160 21),Z5323,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2035 48),(R Z6037 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2949,(R Z6853 u99 99),Z2949,Z2949⟩⟩,⟨⟨Z383,Z4737,Z7748,Z383⟩,⟨(R u32 Z1425 32),Z5482,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2207,(R Z6254 u75 75),Z2207,Z2207⟩,⟨Z3115,Z6999,Z3115,Z3115⟩⟩,⟨⟨(R Z666 u73 73),Z4921,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1637 32),Z5648,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2359 48),Z6398,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,Z7131,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5142,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1864,Z5814,Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6716,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,(R Z7370 u75 75),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3704,Z7408,(R u65 Z65 65)⟩,⟨Z1005,Z5212,Z1005,Z1005⟩,⟨Z1919,Z5857,Z1919,Z1919⟩,⟨Z2662,(R Z6765 u75 75),Z2662,Z2662⟩⟩,⟨⟨Z292,Z3881,Z7545,Z292⟩,⟨(R u32 Z1221 32),Z5376,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2086,Z6075,Z2086,Z2086⟩,⟨(R Z2995 u121 121),Z6894,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4767,(R Z7786 u99 99),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1504 89),Z5533,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2275 112),Z6294,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3154 u121 121),Z7034,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z739,Z5004,Z739,Z739⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5723,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),(R Z6536 u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,Z7161,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3762,Z7451,(R (R Z163 u2 2) u3 3)⟩,⟨Z1034,Z5233,Z1034,Z1034⟩,⟨Z1954,Z5922,Z1954,Z1954⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6787,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z328,Z4072,Z7596,Z328⟩,⟨Z1307,Z5416,Z1307,Z1307⟩,⟨Z2144,Z6116,Z2144,Z2144⟩,⟨(R Z3023 u51 51),Z6932,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z574,Z4802,Z7822,Z574⟩,⟨(R u96 Z1548 96),Z5562,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z6323,Z2318,Z2318⟩,⟨(R u55 Z3226 55),Z7072,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5068,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1759,Z5755,Z1759,Z1759⟩,⟨(R u48 Z2462 48),(R Z6592 u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3501,(R Z7310 u75 75),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z189,Z3816,Z7473,Z189⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5288,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u55 Z1991 55),Z6000,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6815,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z351,Z4220,Z7630,Z351⟩,⟨(R u74 Z1353 74),Z5462,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2178 74),(R Z6233 u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3078,Z6957,Z3078,Z3078⟩⟩,⟨⟨(R u9 Z631 9),Z4900,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1600 96),Z5583,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,Z6364,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7094,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z924,Z5101,Z924,Z924⟩,⟨Z1828,Z5788,Z1828,Z1828⟩,⟨(R u112 Z2483 112),Z6644,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,(R (R Z7353 u75 75) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z267,Z3856,Z7523,Z267⟩,⟨(R u55 Z1167 55),Z5334,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2045 48),Z6042,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2956,Z6860,Z2956,Z2956⟩⟩,⟨⟨Z392,Z4745,Z7757,Z392⟩,⟨(R u96 Z1440 96),Z5486,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,(R Z6261 u75 75),Z2227,Z2227⟩,⟨Z3124,(R Z7003 u99 99),Z3124,Z3124⟩⟩,⟨⟨Z671,Z4926,Z671,Z671⟩,⟨(R u96 Z1644 96),Z5671,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R Z6413 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,(R Z7137 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z970,Z5147,Z970,Z970⟩,⟨Z1870,Z5823,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6724,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,(R Z7376 u75 75),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3715,(R Z7414 u99 99),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1015,Z5218,Z1015,Z1015⟩,⟨Z1924,Z5862,Z1924,Z1924⟩,⟨Z2676,(R Z6771 u75 75),Z2676,Z2676⟩⟩,⟨⟨Z296,Z3984,Z7551,Z296⟩,⟨(R u96 Z1236 96),Z5388,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u9 Z2093 9),Z6092,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2999,Z6900,Z2999,Z2999⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4771,Z7797,(R u74 (R Z510 u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5539,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2285 112),Z6309,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u54 Z3163 54),(R Z7054 u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z747,Z5053,Z747,Z747⟩,⟨(R (R Z1733 u33 33) u50 50),Z5730,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6548,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,Z7172,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z173,Z3767,(R Z7455 u99 99),Z173⟩,⟨Z1041,Z5258,Z1041,Z1041⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R u55 Z2796 55),Z6793,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z333,Z4152,(R Z7602 u99 99),Z333⟩,⟨(R u89 Z1335 89),Z5423,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2162 u10 10),Z6132,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3044,Z6938,Z3044,Z3044⟩⟩,⟨⟨(R Z591 u10 10),Z4808,Z7841,(R Z591 u10 10)⟩,⟨(R u96 Z1558 96),Z5568,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z6328,Z2328,Z2328⟩,⟨(R Z3258 u119 119),Z7076,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5072,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1763,Z5760,Z1763,Z1763⟩,⟨(R u48 Z2471 48),Z6604,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3509,(R Z7314 u75 75),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z193,Z3821,Z7486,Z193⟩,⟨(R Z1142 u85 85),Z5305,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2018,Z6004,Z2018,Z2018⟩,⟨(R u49 Z2895 49),Z6841,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z357,Z4676,(R Z7734 u99 99),Z357⟩,⟨(R u89 Z1390 89),Z5469,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2189,(R Z6237 u75 75),Z2189,Z2189⟩,⟨Z3103,Z6964,Z3103,Z3103⟩⟩,⟨⟨Z648,Z4907,Z648,Z648⟩,⟨(R u96 Z1604 96),Z5597,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,Z6372,Z2344,Z2344⟩,⟨Z3326,Z7100,Z3326,Z3326⟩⟩,⟨⟨(R Z930 u81 81),Z5107,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1843,Z5794,Z1843,Z1843⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6664,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3614,(R Z7360 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z275,Z3862,Z7529,Z275⟩,⟨(R (R Z1196 u85 85) u119 119),Z5338,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2058 112),Z6048,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z6867,Z2965,Z2965⟩⟩,⟨⟨Z404,Z4752,Z7768,Z404⟩,⟨(R u96 Z1450 96),Z5495,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z6268 u75 75),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R Z3131 u53 53),Z7009,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R Z697 u10 10),Z4959,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1648 96),Z5692,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z6418,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3388,(R Z7143 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z980,Z5164,Z980,Z980⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5827,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2605 113),Z6733,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,(R Z7382 u75 75),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R Z7397 u75 75),(R u65 Z24 65)⟩,⟨(R Z988 u81 81),Z5183,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1901,Z5834,Z1901,Z1901⟩,⟨Z2646,Z6740,Z2646,Z2646⟩⟩,⟨⟨Z283,Z3870,(R Z7536 u99 99),Z283⟩,⟨Z1201,Z5362,Z1201,Z1201⟩,⟨(R u112 Z2070 112),Z6064,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,(R Z6885 u75 75),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z497 74),Z4759,(R Z7775 u99 99),(R u74 Z497 74)⟩,⟨Z1466,Z5504,Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R Z6284 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3141,Z7016,Z3141,Z3141⟩⟩,⟨⟨Z706,Z4971,Z706,Z706⟩,⟨(R u96 Z1653 96),Z5707,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z6428,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,Z7150,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7421,(R u65 Z126 65)⟩,⟨Z1021,Z5224,Z1021,Z1021⟩,⟨Z1931,Z5869,Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R Z6778 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z308,Z4028,Z7566,Z308⟩,⟨(R u96 Z1245 96),Z5405,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2104 u33 33),(R Z6106 u75 75),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3009,(R (R Z6923 u75 75) u99 99),Z3009,Z3009⟩⟩,⟨⟨Z519,Z4777,Z7806,Z519⟩,⟨(R u32 Z1530 32),Z5548,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R Z6315 u99 99),Z2303,Z2303⟩,⟨(R Z3205 u118 118),(R Z7061 u75 75),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z773 u75 75),Z5060,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1750,Z5743,Z1750,Z1750⟩,⟨(R u112 Z2433 112),(R Z6572 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3488,(R Z7299 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z178,Z3793,Z7462,Z178⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5266,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1974 u118 118),Z5978,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6800,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z343,Z4184,Z7609,Z343⟩,⟨(R u89 Z1340 89),Z5445,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2168,Z6140,Z2168,Z2168⟩,⟨(R Z3049 u121 121),Z6945,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u9 Z619 9),Z4822,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1575 32),Z5575,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,Z6344,Z2333,Z2333⟩,⟨Z3264,Z7085,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5092,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5776,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6624,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3521,(R (R Z7323 u75 75) u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3830,Z7493,(R u65 Z233 65)⟩,⟨(R Z1147 u118 118),Z5313,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6029,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u49 Z2910 49),(R Z6848 u99 99),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z379,Z4733,Z7741,Z379⟩,⟨(R Z1411 u75 75),Z5478,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2203,(R Z6243 u75 75),Z2203,Z2203⟩,⟨Z3109,Z6993,Z3109,Z3109⟩⟩,⟨⟨Z660,Z4915,Z660,Z660⟩,⟨(R u32 Z1630 32),Z5634,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2350 48),Z6380,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R Z7128 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z936,Z5137,Z936,Z936⟩,⟨Z1859,Z5811,Z1859,Z1859⟩,⟨(R u113 Z2513 113),Z6712,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3619,(R (R Z7367 u75 75) u99 99),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3668,Z7403,(R u65 Z62 65)⟩,⟨Z992,Z5193,Z992,Z992⟩,⟨Z1912,Z5848,Z1912,Z1912⟩,⟨(R (R Z2650 u50 50) u51 51),Z6746,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z288,Z3876,Z7540,Z288⟩,⟨(R u32 Z1215 32),Z5372,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z6070,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,Z6891,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z503 74),Z4763,(R Z7781 u99 99),(R u74 Z503 74)⟩,⟨(R u89 Z1498 89),Z5526,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2269 112),(R Z6290 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,Z7024,Z3151,Z3151⟩⟩,⟨⟨Z724,Z4993,Z724,Z724⟩,⟨(R u96 Z1657 96),Z5715,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z6448,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,Z7156,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3759,Z7446,Z159⟩,⟨Z1027,Z5228,Z1027,Z1027⟩,⟨(R u54 Z1941 54),(R Z5891 u75 75),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 Z2750 54),(R Z6784 u99 99),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4060,Z7591,(R (R Z321 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5412,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6112,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3018,(R Z6929 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u9 Z528 9),Z4782,Z7817,(R u9 Z528 9)⟩,⟨(R u32 Z1535 32),Z5558,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6320,Z2314,Z2314⟩,⟨Z3211,(R Z7067 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5065,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,Z5748,Z1755,Z1755⟩,⟨(R u112 Z2437 112),(R Z6576 u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3496,(R Z7305 u75 75),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z186,Z3810,Z7468,Z186⟩,⟨(R u21 Z1101 21),Z5281,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1988,(R Z5995 u99 99),Z1988,Z1988⟩,⟨(R u55 (R u54 Z2843 54) 55),Z6808,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z348,Z4204,Z7616,Z348⟩,⟨(R u74 Z1349 74),Z5456,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2172 74),Z6160,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3061,Z6951,Z3061,Z3061⟩⟩,⟨⟨(R u9 Z625 9),Z4868,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1581 32),Z5580,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2337,Z6352,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7089,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z920,Z5097,Z920,Z920⟩,⟨Z1821,Z5784,Z1821,Z1821⟩,⟨(R u112 Z2480 112),Z6631,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3564,(R Z7329 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z261,Z3852,Z7499,Z261⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5329,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u48 Z2039 48),(R Z6038 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2950,(R Z6855 u99 99),Z2950,Z2950⟩⟩,⟨⟨Z385,Z4740,Z7751,Z385⟩,⟨(R u32 Z1426 32),Z5483,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,(R (R Z6257 u75 75) u99 99),Z2209,Z2209⟩,⟨Z3117,Z7000,Z3117,Z3117⟩⟩,⟨⟨(R Z667 u73 73),Z4922,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1639 32),Z5649,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2360 48),Z6400,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7134,Z3352,Z3352⟩⟩,⟨⟨Z967,Z5143,Z967,Z967⟩,⟨(R Z1865 u99 99),Z5815,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2551 113),Z6718,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,(R Z7371 u75 75),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3708,Z7409,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1009,Z5213,Z1009,Z1009⟩,⟨Z1920,Z5858,Z1920,Z1920⟩,⟨Z2664,(R Z6766 u75 75),Z2664,Z2664⟩⟩,⟨⟨Z293,Z3885,Z7546,Z293⟩,⟨(R u96 Z1229 96),Z5377,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u9 Z2087 9),Z6076,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2996 u121 121),Z6895,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4768,(R Z7794 u99 99),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 Z1505 89),Z5534,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2279 112),Z6296,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u121 121),Z7035,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z741,Z5008,Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5726,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z6538,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,Z7162,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3763,Z7452,(R (R Z164 u2 2) u3 3)⟩,⟨Z1036,Z5234,Z1036,Z1036⟩,⟨Z1955,Z5930,Z1955,Z1955⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6790,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z329,Z4080,(R Z7597 u99 99),Z329⟩,⟨Z1325,Z5417,Z1325,Z1325⟩,⟨Z2150,Z6120,Z2150,Z2150⟩,⟨(R Z3025 u51 51),Z6933,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z587 u10 10),Z4803,Z7830,(R Z587 u10 10)⟩,⟨(R u96 Z1549 96),Z5563,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6324,Z2319,Z2319⟩,⟨(R u55 Z3229 55),(R Z7073 u99 99),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5069,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1760,Z5757,Z1760,Z1760⟩,⟨(R u48 Z2464 48),(R Z6596 u99 99),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3503,(R (R Z7311 u75 75) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z190,Z3817,Z7476,Z190⟩,⟨(R u54 Z1114 54),Z5290,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u55 Z1993 55),Z6001,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6817,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z352,Z4228,Z7631,Z352⟩,⟨Z1360,Z5463,Z1360,Z1360⟩,⟨(R u74 Z2180 74),(R Z6234 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3080,Z6958,Z3080,Z3080⟩⟩,⟨⟨Z634,Z4903,Z634,Z634⟩,⟨(R u96 Z1601 96),Z5584,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,(R Z6365 u99 99),Z2341,Z2341⟩,⟨Z3318,Z7097,Z3318,Z3318⟩⟩,⟨⟨Z926,Z5104,Z926,Z926⟩,⟨Z1834,Z5791,Z1834,Z1834⟩,⟨(R u112 Z2484 112),Z6648,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3595,(R Z7354 u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3859,Z7524,(R (R Z268 u2 2) u5 5)⟩,⟨Z1180,Z5335,Z1180,Z1180⟩,⟨(R u48 Z2047 48),Z6044,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z6862,Z2958,Z2958⟩⟩,⟨⟨Z395,Z4747,Z7758,Z395⟩,⟨(R u96 Z1444 96),Z5487,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2236 u99 99),(R Z6262 u75 75),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3126 u53 53),(R Z7006 u99 99),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z679,Z4928,Z679,Z679⟩,⟨(R u96 Z1645 96),Z5679,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R Z6414 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3380,(R Z7138 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z971,Z5148,Z971,Z971⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z6725,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,(R Z7377 u75 75),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3719,Z7415,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1016,Z5220,Z1016,Z1016⟩,⟨Z1925,Z5863,Z1925,Z1925⟩,⟨Z2677,(R Z6772 u75 75),Z2677,Z2677⟩⟩,⟨⟨Z297,Z3988,Z7554,Z297⟩,⟨(R u96 Z1238 96),Z5389,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2095,Z6096,Z2095,Z2095⟩,⟨Z3000,(R Z6917 u75 75),Z3000,Z3000⟩⟩,⟨⟨(R u9 Z513 9),Z4773,Z7800,(R u9 Z513 9)⟩,⟨(R u32 Z1520 32),Z5540,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6310,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u54 Z3166 54),(R Z7055 u75 75),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z748,Z5056,Z748,Z748⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5731,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6560,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3458,(R Z7293 u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z174,Z3769,(R Z7458 u99 99),Z174⟩,⟨(R u21 Z1044 21),Z5259,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1968,Z5956,Z1968,Z1968⟩,⟨(R u55 Z2797 55),Z6796,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z335,Z4160,(R Z7603 u99 99),Z335⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5426,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2164,(R Z6133 u99 99),Z2164,Z2164⟩,⟨Z3045,Z6939,Z3045,Z3045⟩⟩,⟨⟨(R u74 Z605 74),Z4811,Z7842,(R u74 Z605 74)⟩,⟨(R u96 Z1559 96),Z5569,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z6340,Z2329,Z2329⟩,⟨(R Z3259 u119 119),Z7079,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z883,Z5074,Z883,Z883⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨(R u112 Z2472 112),Z6605,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3512,(R Z7317 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3822,Z7487,(R u65 Z221 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5306,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6008,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u49 Z2898 49),Z6842,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z360,Z4692,(R Z7735 u99 99),Z360⟩,⟨Z1395,Z5470,Z1395,Z1395⟩,⟨Z2192,(R Z6238 u75 75),Z2192,Z2192⟩,⟨Z3104,Z6965,Z3104,Z3104⟩⟩,⟨⟨Z652,Z4910,Z652,Z652⟩,⟨(R u96 Z1605 96),Z5604,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,Z6373,Z2345,Z2345⟩,⟨Z3328,Z7101,Z3328,Z3328⟩⟩,⟨⟨(R Z931 u81 81),Z5109,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1844,Z5801,Z1844,Z1844⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,(R Z7361 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z276,Z3863,Z7530,Z276⟩,⟨(R (R Z1197 u85 85) u119 119),Z5339,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2061 112),Z6050,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2967 u50 50),Z6868,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z405,Z4753,(R Z7769 u99 99),Z405⟩,⟨(R u96 Z1451 96),Z5499,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6270 u75 75),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3133,Z7010,Z3133,Z3133⟩⟩,⟨⟨(R u74 Z702 74),Z4960,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1649 96),Z5698,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z6419,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3390,(R Z7144 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R Z983 u81 81),Z5166,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5828,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2616 113),Z6734,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3649,(R Z7386 u75 75),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3661,Z7398,(R u65 Z27 65)⟩,⟨Z989,Z5186,Z989,Z989⟩,⟨Z1905,Z5836,Z1905,Z1905⟩,⟨Z2647,Z6741,Z2647,Z2647⟩⟩,⟨⟨Z284,Z3873,(R Z7537 u99 99),Z284⟩,⟨(R u32 Z1206 32),Z5363,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),(R Z6065 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2987,Z6886,Z2987,Z2987⟩⟩,⟨⟨(R u74 Z498 74),Z4760,(R Z7776 u99 99),(R u74 Z498 74)⟩,⟨(R u21 Z1474 21),Z5505,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2254 48),(R Z6285 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3145,Z7019,Z3145,Z3145⟩⟩,⟨⟨(R u74 Z714 74),Z4975,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1654 96),Z5708,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z6440,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,Z7151,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3741,Z7422,(R (R Z139 u75 75) u99 99)⟩,⟨Z1022,Z5225,Z1022,Z1022⟩,⟨(R u54 Z1932 54),Z5870,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),Z6779,(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z309,Z4032,(R Z7588 u99 99),Z309⟩,⟨(R u96 Z1247 96),Z5407,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R Z6108 u75 75),Z2110,Z2110⟩,⟨Z3011,(R Z6924 u75 75),Z3011,Z3011⟩⟩,⟨⟨Z522,Z4778,Z7807,Z522⟩,⟨(R u32 Z1531 32),Z5550,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R Z6316 u99 99),Z2306,Z2306⟩,⟨(R Z3206 u118 118),(R Z7062 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z774,Z5062,Z774,Z774⟩,⟨Z1751,Z5745,Z1751,Z1751⟩,⟨(R u112 Z2434 112),(R Z6573 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,(R Z7300 u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z183,Z3794,Z7465,Z183⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5267,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1975 u118 118),Z5980,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6803,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z344,Z4188,Z7611,Z344⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5453,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u74 Z2169 74),Z6142,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3051 u121 121),Z6946,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z621,Z4848,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5576,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,Z6346,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7086 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5093,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u112 Z2477 112),Z6626,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3522,(R Z7324 u75 75),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3842,Z7494,(R u65 Z238 65)⟩,⟨Z1148,Z5316,Z1148,Z1148⟩,⟨(R (R Z2029 u99 99) u119 119),Z6030,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2946,(R Z6849 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4734,Z7746,Z380⟩,⟨(R u32 Z1420 32),Z5479,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,(R Z6244 u75 75),Z2204,Z2204⟩,⟨Z3111,Z6994,Z3111,Z3111⟩⟩,⟨⟨Z664,Z4917,Z664,Z664⟩,⟨(R u32 Z1633 32),Z5643,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),Z6392,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,Z7129,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5138,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z5812,Z1860,Z1860⟩,⟨(R u113 Z2516 113),Z6713,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R (R Z7368 u75 75) u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3670,Z7404,(R u74 (R u65 Z63 65) 74)⟩,⟨Z993,Z5208,Z993,Z993⟩,⟨Z1917,Z5849,Z1917,Z1917⟩,⟨(R (R Z2651 u50 50) u51 51),Z6747,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z289,Z3878,Z7543,Z289⟩,⟨(R u32 Z1218 32),Z5373,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨(R Z2993 u121 121),(R Z6892 u99 99),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4764,(R Z7784 u99 99),(R u74 Z504 74)⟩,⟨(R u89 Z1499 89),Z5529,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2273 112),(R Z6292 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u121 121),Z7025,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z735,Z4994,Z735,Z735⟩,⟨(R u96 Z1658 96),Z5720,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),(R Z6533 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,Z7157,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z7447,Z160⟩,⟨Z1028,Z5231,Z1028,Z1028⟩,⟨(R u54 Z1943 54),Z5895,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2754 54),Z6785,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4064,Z7594,(R (R Z323 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5413,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6113,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3020 u51 51),(R Z6930 u75 75),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z531,Z4783,Z7820,Z531⟩,⟨(R u96 Z1546 96),Z5560,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6321,Z2315,Z2315⟩,⟨(R u55 Z3222 55),Z7068,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5066,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1756,Z5749,Z1756,Z1756⟩,⟨(R u48 Z2457 48),(R Z6577 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,(R Z7306 u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z187,Z3811,Z7471,Z187⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5284,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u55 Z1989 55),(R Z5996 u99 99),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R u54 Z2844 54) 55),Z6810,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨Z349,Z4212,Z7617,Z349⟩,⟨(R u74 Z1350 74),Z5459,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2176,Z6164,Z2176,Z2176⟩,⟨Z3075,Z6952,Z3075,Z3075⟩⟩,⟨⟨Z628,Z4875,Z628,Z628⟩,⟨(R u32 Z1582 32),Z5581,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6361,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7092,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z922,Z5098,Z922,Z922⟩,⟨Z1822,Z5785,Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z6632,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3566,(R Z7330 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z262,Z3854,Z7500,Z262⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5330,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u48 Z2041 48),(R Z6040 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2952,Z6856,Z2952,Z2952⟩⟩,⟨⟨Z386,Z4742,Z7752,Z386⟩,⟨(R u32 Z1431 32),Z5484,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2212,(R (R Z6258 u75 75) u99 99),Z2212,Z2212⟩,⟨Z3118,(R Z7001 u99 99),Z3118,Z3118⟩⟩,⟨⟨(R Z669 u73 73),Z4923,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),Z5668,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z6409,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,Z7135,Z3372,Z3372⟩⟩,⟨⟨Z968,Z5144,Z968,Z968⟩,⟨(R Z1866 u99 99),Z5816,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2552 113),Z6721,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3637,(R Z7374 u75 75),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3710,Z7410,(R u65 Z67 65)⟩,⟨Z1010,Z5214,Z1010,Z1010⟩,⟨Z1922,Z5859,Z1922,Z1922⟩,⟨Z2670,(R Z6769 u75 75),Z2670,Z2670⟩⟩,⟨⟨Z294,Z3976,Z7549,Z294⟩,⟨(R u96 Z1232 96),Z5381,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2089,Z6080,Z2089,Z2089⟩,⟨(R Z2997 u121 121),Z6898,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4769,(R Z7795 u99 99),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1508,Z5537,Z1508,Z1508⟩,⟨(R u112 Z2280 112),Z6298,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u121 121),Z7036,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z743,Z5023,Z743,Z743⟩,⟨Z1712,Z5727,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z6540,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,Z7170,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3764,(R Z7453 u99 99),(R (R Z165 u2 2) u3 3)⟩,⟨Z1037,Z5249,Z1037,Z1037⟩,⟨Z1957,Z5942,Z1957,Z1957⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6791,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z330,Z4100,(R Z7598 u99 99),Z330⟩,⟨(R (R Z1330 u10 10) u25 25),Z5420,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2153,Z6129,Z2153,Z2153⟩,⟨Z3034,Z6936,Z3034,Z3034⟩⟩,⟨⟨(R Z588 u10 10),Z4804,Z7831,(R Z588 u10 10)⟩,⟨(R u96 Z1556 96),Z5564,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6325,Z2326,Z2326⟩,⟨Z3234,Z7074,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5070,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1761,Z5758,Z1761,Z1761⟩,⟨(R u48 Z2467 48),(R Z6597 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3505,(R Z7312 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z191,Z3818,Z7477,Z191⟩,⟨Z1133,Z5291,Z1133,Z1133⟩,⟨(R u55 Z1996 55),Z6002,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6839 u99 99),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z353,Z4512,Z7632,Z353⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨(R u74 Z2182 74),(R Z6235 u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3087,Z6961,Z3087,Z3087⟩⟩,⟨⟨(R u9 Z637 9),Z4904,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1602 96),Z5585,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,(R Z6368 u99 99),Z2342,Z2342⟩,⟨Z3320,(R Z7098 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z927,Z5105,Z927,Z927⟩,⟨Z1838,Z5792,Z1838,Z1838⟩,⟨(R u112 Z2485 112),Z6650,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3596,(R Z7355 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3860,Z7525,(R (R Z270 u2 2) u5 5)⟩,⟨Z1191,Z5336,Z1191,Z1191⟩,⟨(R u48 Z2048 48),Z6045,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z6863,Z2959,Z2959⟩⟩,⟨⟨Z398,Z4750,Z7766,Z398⟩,⟨(R u96 Z1445 96),Z5490,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6264 u75 75),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R Z3127 u53 53),(R Z7007 u99 99),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R Z694 u10 10),Z4955,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1646 96),Z5681,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R Z6416 u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,(R Z7139 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z972,Z5152,Z972,Z972⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨(R Z2574 u118 118),Z6730,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3644,(R Z7380 u75 75),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3724,Z7416,(R u65 Z71 65)⟩,⟨Z1017,Z5221,Z1017,Z1017⟩,⟨(R u54 Z1927 54),Z5864,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2678,(R Z6773 u75 75),Z2678,Z2678⟩⟩,⟨⟨Z298,Z3992,Z7556,Z298⟩,⟨(R u96 Z1241 96),Z5393,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u9 Z2096 9),Z6098,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3002,(R Z6918 u75 75),Z3002,Z3002⟩⟩,⟨⟨(R u9 Z515 9),Z4774,Z7801,(R u9 Z515 9)⟩,⟨(R u32 Z1521 32),Z5541,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6312,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u54 Z3167 54),(R Z7058 u75 75),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z764,Z5057,Z764,Z764⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5734,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6564,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,(R Z7294 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z175,Z3771,(R Z7459 u99 99),Z175⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5261,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1971 u118 118),(R Z5966 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u55 Z2807 55),(R Z6797 u99 99),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z336,Z4168,(R Z7604 u99 99),Z336⟩,⟨(R u89 Z1337 89),Z5427,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2165,(R Z6134 u99 99),Z2165,Z2165⟩,⟨(R Z3046 u121 121),Z6940,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u74 Z606 74),Z4812,Z7852,(R u74 Z606 74)⟩,⟨(R u96 Z1560 96),Z5570,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2330,Z6341,Z2330,Z2330⟩,⟨Z3260,Z7080,Z3260,Z3260⟩⟩,⟨⟨Z894,Z5080,Z894,Z894⟩,⟨(R (R Z1786 u33 33) u51 51),Z5765,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6608,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3515,(R Z7318 u75 75),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3823,Z7488,(R u65 Z225 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5308,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z2025 u99 99),Z6020,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u49 Z2901 49),Z6845,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z366,Z4716,(R Z7738 u99 99),Z366⟩,⟨(R u89 Z1397 89),Z5473,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2198,(R Z6240 u75 75),Z2198,Z2198⟩,⟨Z3105,Z6968,Z3105,Z3105⟩⟩,⟨⟨Z653,Z4911,Z653,Z653⟩,⟨(R u96 Z1607 96),Z5608,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2346,Z6374,Z2346,Z2346⟩,⟨Z3331,Z7104,Z3331,Z3331⟩⟩,⟨⟨(R Z932 u81 81),Z5110,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1856,Z5803,Z1856,Z1856⟩,⟨(R u113 Z2507 113),Z6672,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,(R (R Z7362 u75 75) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z277,Z3866,(R Z7531 u99 99),Z277⟩,⟨(R (R Z1198 u85 85) u119 119),Z5353,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2064 112),Z6052,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2968 u50 50),Z6881,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4754,(R Z7770 u99 99),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1452 96),Z5501,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2241 u75 75) u99 99),(R Z6272 u75 75),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3135,Z7013,Z3135,Z3135⟩⟩,⟨⟨(R u74 Z703 74),Z4961,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1650 96),Z5702,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),Z6420,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3392,Z7145,Z3392,Z3392⟩⟩,⟨⟨(R Z984 u81 81),Z5167,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5831,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2626 u99 99) u119 119),Z6735,(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩,⟨Z3651,(R Z7387 u75 75),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41665 ok41665)
