import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s30664 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8043699229632225706000) (lf 1138823) (lf 1138823)) (node (lf 12483674250) (lf 141303619682337) (lf 12483674250) (lf 12483674250)) (node (lf 114912858300615) (lf 8560181039900245147660) (lf 114912858300615) (lf 114912858300615)) (lf 134705544077493)) (node (node (lf 918828892453707914) (lf 7600896314765679738910) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1098981675520925860) (lf 141297579343898) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16577667287) (lf 8560027925209495666714) (lf 16577667287) (lf 16577667287)) (lf 1153060609204125884)) (node (node (lf 117659959279750) (lf 7527109346167288709164) (lf 117659959279750) (lf 117659959279750)) (node (lf 17114325179) (lf 141300532609094) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 8560199067492894195748) (lf 17114587355) (lf 17114587355)) (lf 3211559)) (node (node (lf 160531650773029) (lf 9298140900131284402234) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485861384) (lf 882780298319118344) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 8560199086184591867974) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211625))) (node (node (node (lf 40134926082057) (lf 7527109335172172431384) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 1157552656710696968) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 7453178238191565750286) (lf 5436448841) (lf 5436448841)) (lf 13798732086116386258998)) (node (node (lf 113811198828687) (lf 9150666011339979096094) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 1157559254988521498) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 84669643505690) (lf 8120901705) (lf 8120901705)) (lf 3219847)) (node (node (lf 50031738724379) (lf 8855337970971087274030) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 1157560359734657128) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 7453367402570055188518) (lf 1826977) (lf 1826977)) (lf 3359031)) (node (node (lf 161631833538599) (lf 8855419050058031251528) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560226109437932765320) (lf 9002902895471056437256) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429788193594314407980) (lf 3228021))) (node (node (node (lf 900812294652559497) (lf 6862972507520915324956) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703085) (lf 1157552656979132428) (lf 7583703085) (lf 7583703085)) (node (lf 8855378520966094717072) (lf 7305658328797149446158) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 113643749955258445145505848)) (node (node (lf 82209907429036952849055752) (lf 7379535391378320605224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341787) (lf 909818394999078950) (lf 4228341787) (lf 4228341787)) (node (lf 6107521051) (lf 9002920919765170602010) (lf 6107521051) (lf 6107521051)) (lf 3211535)) (node (node (lf 10478164982626875817996) (lf 9150422830154240180278) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 178125984563269) (lf 639585917232857096) (lf 178125984563269) (lf 178125984563269)) (node (lf 16242229476) (lf 1044942872669356082) (lf 16242229476) (lf 16242229476)) (lf 3260743)) (node (node (lf 31338833174537) (lf 9372026965513663807564) (lf 31338833174537) (lf 31338833174537)) (node (lf 119860593524939) (lf 9002650696090946486284) (lf 119860593524939) (lf 119860593524939)) (lf 1974385) (lf 3187075))) (node (node (node (lf 1207006483456327693) (lf 8855419025868775440412) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 63225610018867) (lf 1157536164438687758) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443449557) (lf 9076680867865308987406) (lf 16443449557) (lf 16443449557)) (lf 8523767899)) (node (node (lf 116560313417880) (lf 9371864816135868874792) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058221) (lf 10805411890) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 909817289648783396) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 10551960982613844549646) (lf 9298276005921082507318) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 179226167328839) (lf 9076491713382424199176) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577781927) (lf 135247849947186) (lf 16577781927) (lf 16577781927)) (lf 3424597)) (node (node (lf 128105521160357) (lf 9372081014206750490710) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793849541) (lf 747674507313201164) (lf 121509793849541) (lf 121509793849541)) (lf 942131) (lf 7526983229984559317008)))) (node (node (node (node (lf 11208302727) (lf 9298140877041540218896) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 747686057956655112) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 909804097791148044) (lf 114912858267791) (lf 114912858267791)) (lf 9150688575524852891828)) (node (node (lf 43432789811215) (lf 9297996769550045495326) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544570728498) (lf 1157533966220705818) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16577716439) (lf 747682203894595610) (lf 16577716439) (lf 16577716439)) (lf 14093889002893308837950)) (node (node (lf 10330573028833030774792) (lf 8855355984270085161004) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 1044946171204288545) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1044925280752042020) (lf 14967038111) (lf 14967038111)) (lf 3375401)) (node (node (lf 125905692598437) (lf 9372026955618059157562) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 74774038855688) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 1044943972449714246) (lf 893035) (lf 893035)) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 8043699234030272217112) (lf 84122371432583) (lf 84122371432583)) (node (lf 1450159) (lf 1157560353292206088) (lf 1450159) (lf 1450159)) (node (lf 5436416017) (lf 9076491716680959082510) (lf 5436416017) (lf 5436416017)) (lf 140204310192311)) (node (node (lf 7600842271574581174406) (lf 9372062969021915398174) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639145) (lf 891802896977936420) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 7453367395972985421850) (lf 16711885015) (lf 16711885015)) (lf 3416479)) (node (node (lf 120407194837147) (lf 9150666020136072118318) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 1157560360539963508) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 9076680881059448520742) (lf 1810593) (lf 1810593)) (lf 3506497)) (node (node (lf 100617059360903) (lf 9372062992111659581512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 9002920909869565952008) (lf 1663051) (lf 1663051)) (lf 17114734799) (lf 3211639))) (node (node (node (lf 13624254603) (lf 8043618171436002656284) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 1157560353560641548) (lf 11879702701) (lf 11879702701)) (node (lf 16309248215) (lf 9002758783581515202574) (lf 16309248215) (lf 16309248215)) (lf 9445854497302812360920)) (node (node (lf 7674566190327676371080) (lf 9150422822457658785832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 104466222637210) (lf 1098969579348983846) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070875) (lf 9076843004048964386842) (lf 14967070875) (lf 14967070875)) (lf 3375377)) (node (node (lf 10537361549) (lf 9150485880549023481910) (lf 10537361549) (lf 10537361549)) (node (lf 125907840344261) (lf 639585921125171208) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 909835981346619442) (lf 16443547845) (lf 16443547845)) (lf 3457353)) (node (node (lf 89464347826477860678565896) (lf 8855419053356566134862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 7231817308207136849932) (lf 1679437) (lf 1679437)) (lf 13577380161131920359472) (lf 3391869))) (node (node (node (lf 95117487743115) (lf 9150666010240467468316) (lf 95117487743115) (lf 95117487743115)) (node (lf 7717969971) (lf 88520216379406) (lf 7717969971) (lf 7717969971)) (node (lf 1810645) (lf 909805197302775822) (lf 1810645) (lf 1810645)) (lf 13946306041454841905242)) (node (node (lf 12282224793) (lf 9150548923247225389096) (lf 12282224793) (lf 12282224793)) (node (lf 16980091053) (lf 891820489163980868) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1107975676205875236) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 1318945) (lf 9150485882748046737466) (lf 1318945) (lf 1318945)) (node (lf 1035945575865450695) (lf 7305649318299359805448) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642281) (lf 891820485607211076) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 8560081976655523119240) (lf 9298276025712291807322) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121509793800333) (lf 747674511205515276) (lf 121509793800333) (lf 121509793800333)) (lf 2007157) (lf 7379454313390888255504)))) (node (node (node (node (lf 13355835527) (lf 6862891440528599253016) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 74775448141832) (lf 11879686309) (lf 11879686309)) (node (lf 13893197967) (lf 1098955282677858316) (lf 13893197967) (lf 13893197967)) (lf 66528440377431)) (node (node (lf 1216014783430656015) (lf 8043699237328807100446) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12819292327) (lf 1157536165243994138) (lf 12819292327) (lf 12819292327)) (node (lf 2023639) (lf 8560036932408750424090) (lf 2023639) (lf 2023639)) (lf 1056893)) (node (node (lf 14563877001) (lf 8043708252224643252268) (lf 14563877001) (lf 14563877001)) (node (lf 516145) (lf 141300801044554) (lf 516145) (lf 516145)) (node (lf 778329) (lf 882796790993535014) (lf 778329) (lf 778329)) (lf 3391789)) (node (node (lf 125355869667493) (lf 9371864833728054919240) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107132035269) (lf 7453367386077380771848) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 1044946171472969802) (lf 68726792478797) (lf 68726792478797)) (lf 3375473))) (node (node (node (lf 110512261111943) (lf 9372062965723380514840) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226767) (lf 738678858970333196) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 7305649321597894688782) (lf 16174948559) (lf 16174948559)) (lf 9150697582724241866934)) (node (node (lf 26939175854093) (lf 9297933724652820332584) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622837) (lf 141298250907684) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 9076680874462378754074) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 120407194820747) (lf 9371765743541136310324) (lf 120407194820747) (lf 120407194820747)) (node (lf 1450145) (lf 7231754255613330292744) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 9002902911963730853926) (lf 2105553) (lf 2105553)) (lf 3195205)) (node (node (lf 1035923583082487942) (lf 8855401037858544992332) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1486237360290627659) (lf 1107960283043561480) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 17114652847) (lf 3342711))) (node (node (node (lf 1269899) (lf 9371783744745506291740) (lf 1269899) (lf 1269899)) (node (lf 11879686313) (lf 1157515273717448718) (lf 11879686313) (lf 11879686313)) (node (lf 16242131158) (lf 909805195020877838) (lf 16242131158) (lf 16242131158)) (lf 9445854496202495295672)) (node (node (lf 417819) (lf 7600959370658021179432) (lf 417819) (lf 417819)) (node (lf 8389107765) (lf 141300398063666) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 747687701452734500) (lf 1810525) (lf 1810525)) (lf 3490065)) (node (node (lf 14832345229) (lf 9150512902146787754038) (lf 14832345229) (lf 14832345229)) (node (lf 125358017413317) (lf 6125012661583527231496) (lf 125358017413317) (lf 125358017413317)) (node (lf 1908967) (lf 1107994367903711282) (lf 1908967) (lf 1908967)) (lf 3244363)) (node (node (lf 128104447402149) (lf 9372081009808703979598) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 693631315676971020) (lf 59928551710789) (lf 59928551710789)) (lf 16174948529) (lf 3506559))) (node (node (node (lf 112711552835723) (lf 7379454321087469649950) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363464596172608782372) (lf 1098956383061966862) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564368581) (lf 1098956382189486094) (lf 14564368581) (lf 14564368581)) (lf 8389566573)) (node (node (lf 14429905049) (lf 9371927866530652176424) (lf 14429905049) (lf 14429905049)) (node (lf 4228309039) (lf 1044942876494856260) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 882795694166409252) (lf 6376087583) (lf 6376087583)) (lf 3408159)) (node (node (lf 270353) (lf 9298077849736501100602) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 9076536749378697986056) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 909834884116725828) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539297)) (node (node (lf 12550791341) (lf 9372063014101892137072) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989769868) (lf 1044912086343630860) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727329169461) (lf 9371765723749927010320)))) (node (node (node (node (lf 1122313) (lf 9297870665461944008728) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 1157533965012746248) (lf 12684992653) (lf 12684992653)) (node (lf 8191291231262545068174) (lf 6125012664882062114830) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826975031351)) (node (node (lf 96216999387271) (lf 8855419026968287068190) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 88521021685786) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 882790193923768346) (lf 8120901719) (lf 8120901719)) (lf 2105597)) (node (node (lf 1269787) (lf 9372080991117006307372) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 1157560357721391178) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 91266713272358) (lf 1827037) (lf 1827037)) (lf 3326259)) (node (node (lf 30239724216359) (lf 9371900862525073948744) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 9076680864566774104072) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1107996566927278154) (lf 68727060930605) (lf 68727060930605)) (lf 3482023))) (node (node (node (lf 756688309946753158) (lf 9297870667660967264284) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11745419407) (lf 882794047046451212) (lf 11745419407) (lf 11745419407)) (node (lf 14027432081) (lf 9002749776382260445198) (lf 14027432081) (lf 14027432081)) (lf 66528440393833)) (node (node (lf 44533509398537) (lf 7379517376979811090472) (lf 44533509398537) (lf 44533509398537)) (node (lf 1531963) (lf 141298384650278) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9002902905366661087258) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 981886983952629915) (lf 9372026952319524274228) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 9002641686692668473352) (lf 1613893) (lf 1613893)) (node (lf 23757471850) (lf 9076707902657212792870) (lf 23757471850) (lf 23757471850)) (lf 3342661)) (node (node (lf 26940786663461) (lf 9298140910026889052236) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 7231763265011608305676) (lf 120410416455883) (lf 120410416455883)) (lf 139654084739246) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 9371864809538799108124) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 141296774037518) (lf 16174686377) (lf 16174686377)) (node (lf 1531274456747122756) (lf 1107963581577969678) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 8523849787)) (node (node (lf 14295670937) (lf 9150485872852442087464) (lf 14295670937) (lf 14295670937)) (node (lf 12685107381) (lf 141300532297778) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 747687705345048612) (lf 8389369941) (lf 8389369941)) (lf 3408153)) (node (node (lf 52228882915343) (lf 9150566945342316298294) (lf 52228882915343) (lf 52228882915343)) (node (lf 47834058006599) (lf 7453178234893030866952) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023655) (lf 1107996566926999602) (lf 2023655) (lf 2023655)) (lf 3490125)) (node (node (lf 128104447402121) (lf 9372062998708729348180) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 7231862344203410636812) (lf 59928551661581) (lf 59928551661581)) (lf 958579) (lf 7600761199080276983824))) (node (node (node (lf 112711552966797) (lf 9297942726354516951070) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 1157515274522755098) (lf 12416622757) (lf 12416622757)) (node (lf 65426915254343) (lf 738675004639838234) (lf 65426915254343) (lf 65426915254343)) (lf 8389500989)) (node (node (lf 100066162573446) (lf 9298275998224501112872) (lf 100066162573446) (lf 100066162573446)) (node (lf 8523341855) (lf 1157560357318737988) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 8560181053094384680996) (lf 6375989279) (lf 6375989279)) (lf 3260709)) (node (node (lf 1319057) (lf 8855401027962940342330) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 7453232278088559411208) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 9076843027138708570180) (lf 128108474212521) (lf 128108474212521)) (lf 3260771)) (node (node (lf 102266259734666) (lf 141300398063649) (lf 102266259734666) (lf 102266259734666)) (node (lf 44535523139655) (lf 7453367388276404027404) (lf 44535523139655) (lf 44535523139655)) (lf 13724936101522781667380) (lf 9371783738148436525072))))) (node (node (node (node (node (lf 1130630) (lf 9298077826646756917264) (lf 1130630) (lf 1130630)) (node (lf 1417261) (lf 1157502079175065608) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 891789699281633292) (lf 14027448523) (lf 14027448523)) (lf 9298276040563618513108)) (node (node (lf 918828892453732493) (lf 8043618172535514284062) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499191) (lf 882794047985975322) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 738675008532152346) (lf 1777879) (lf 1777879)) (lf 140754468700348)) (node (node (lf 1253401) (lf 9371846803936382615596) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 1157559257941311558) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 909817291930681380) (lf 14967070879) (lf 14967070879)) (lf 3227943)) (node (node (lf 160532187643941) (lf 9371927876426256826426) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912455614661) (lf 891787497708077064) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150634525732254580904) (lf 909835983628353606) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309929))) (node (node (node (lf 1188989885655154697) (lf 8043618169236979400728) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 34637770711055) (lf 141296371859464) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 8559982882616152113166) (lf 7583965261) (lf 7583965261)) (lf 140204444672215)) (node (node (lf 6420178585566483398790) (lf 9298239963929923944478) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639529) (lf 1157560354500165658) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 1098962979258777626) (lf 8120901657) (lf 8120901657)) (lf 3252619)) (node (node (lf 50031738740763) (lf 9150485876150976970798) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 134151224066156) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 8560172046994641551398) (lf 1810649) (lf 1810649)) (lf 3350935)) (node (node (lf 100617059377319) (lf 9298239987019668127816) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262138234951729288) (lf 9076689871766028861448) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13429734148749316948012) (lf 3277173))) (node (node (node (lf 9597722763) (lf 9371765730346996776988) (lf 9597722763) (lf 9597722763)) (node (lf 3288670225) (lf 141296640294924) (lf 3288670225) (lf 3288670225)) (node (lf 14698602709) (lf 7453232281387094294542) (lf 14698602709) (lf 14698602709)) (lf 113643749955257345633878072)) (node (node (lf 79724190736521) (lf 7527109343968265453608) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959840795) (lf 1157536166049300518) (lf 3959840795) (lf 3959840795)) (node (lf 14832853195) (lf 9076707896060143026202) (lf 14832853195) (lf 14832853195)) (lf 3244303)) (node (node (lf 10478164998020239958042) (lf 9297996782744185028662) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 178126521434181) (lf 7231763262812585050120) (lf 178126521434181) (lf 178126521434181)) (node (lf 16443580645) (lf 107759387836466) (lf 16443580645) (lf 16443580645)) (lf 3293511)) (node (node (lf 57727112241161) (lf 9298276018015710412876) (lf 57727112241161) (lf 57727112241161)) (node (lf 113263389532298) (lf 6051225687487578062860) (lf 113263389532298) (lf 113263389532298)) (lf 13577380161132188991568) (lf 3219847))) (node (node (node (lf 1207006484530069517) (lf 9150566931048665137180) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3959857203) (lf 1044923633766301710) (lf 3959857203) (lf 3959857203)) (node (lf 1777877) (lf 7453376396575170412558) (lf 1777877) (lf 1777877)) (lf 8523702363)) (node (node (lf 14228553880) (lf 8855364989270316662824) (lf 14228553880) (lf 14228553880)) (node (lf 12685058205) (lf 17247862834) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 1044925280483164196) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 10671579279) (lf 9372062982216054931510) (lf 10671579279) (lf 10671579279)) (node (lf 118211393167559) (lf 6125057697579801018376) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 1108019656671526962) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 128104447385737) (lf 9150666044325327929434) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 7231871351402665394188) (lf 112713566560397) (lf 112713566560397)) (lf 16577896691) (lf 7600770206279531741200)))) (node (node (node (node (lf 13355786375) (lf 9372026932528314974224) (lf 13355786375) (lf 13355786375)) (node (lf 11068316686594672459788) (lf 1157516372826439688) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439695047) (lf 9002920912068589207564) (lf 122609439695047) (lf 122609439695047)) (lf 9298262528114529304756)) (node (node (lf 43433863553039) (lf 9371783745845017919518) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 909811792090505242) (lf 12416639143) (lf 12416639143)) (node (lf 1827031) (lf 7231871359099246788634) (lf 1827031) (lf 1827031)) (lf 1153061708849987774)) (node (node (lf 1253513) (lf 9150503889449974857772) (lf 1253513) (lf 1253513)) (node (lf 17114325167) (lf 1044946175029739594) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 1098968476817391652) (lf 17114587343) (lf 17114587343)) (lf 3457321)) (node (node (lf 125906229469349) (lf 9298276008120105762874) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 1098953083654127624) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742795) (lf 9076843028238220197958) (lf 7315742795) (lf 7315742795)) (lf 3260781))) (node (node (node (lf 92918464454791) (lf 9298077831044803428376) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702695) (lf 1157503178955145228) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 6125057700878335901710) (lf 7583965201) (lf 7583965201)) (lf 9372063017957968363734)) (node (node (lf 7600842271574514024582) (lf 9372080983420424912926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711622839) (lf 1157533966891794468) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 8560172040397571784730) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 120407060603019) (lf 9372026949020989390894) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515697) (lf 5239505895649074839560) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 7453376409769309945894) (lf 1777873) (lf 1777873)) (lf 3522881)) (node (node (lf 127005875364007) (lf 9372081006510169096264) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 9076707886164538376200) (lf 50033081294923) (lf 50033081294923)) (lf 17114734767) (lf 3252619))) (node (node (node (lf 10403045515) (lf 8855274910680699322396) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 725164211931660302) (lf 11879702697) (lf 11879702697)) (node (lf 14631485652) (lf 9076545759876487626766) (lf 14631485652) (lf 14631485652)) (lf 9445854497302812360888)) (node (node (lf 7674638256168252850316) (lf 9297996775047603634216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 1157559255793827878) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 1098962979259252762) (lf 122610245001371) (lf 122610245001371)) (lf 3408145)) (node (node (lf 12684861595) (lf 9298059833138968330294) (lf 12684861595) (lf 12684861595)) (node (lf 125908377247941) (lf 9002650693891923230728) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1044943972181000242) (lf 16443547813) (lf 16443547813)) (lf 3539273)) (node (node (lf 97318121824421) (lf 9298140911126400680014) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 7305604284502109274124) (lf 44535388921925) (lf 44535388921925)) (lf 111225898279994892218925104) (lf 3416479))) (node (node (node (lf 112709673787531) (lf 9372026939125384740892) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289920815357227335731) (lf 141296774512654) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16443416773) (lf 9002920913168100835342) (lf 16443416773) (lf 16443416773)) (lf 13946306041454841905210)) (node (node (lf 14429708441) (lf 8855419032465845207080) (lf 14429708441) (lf 14429708441)) (node (lf 16980091037) (lf 1157533969039278148) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 7305793448880598712356) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 270367) (lf 9371846811632964010042) (lf 270367) (lf 270367)) (node (lf 1035941177416278150) (lf 7453223270889304653832) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129453998121) (lf 9002902928456405270596) (lf 62129453998121) (lf 62129453998121)) (lf 3440993)) (node (node (lf 8560118005452542083208) (lf 9372063002007264231514) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 990906280989769924) (lf 882782497342373900) (lf 990906280989769924) (lf 990906280989769924)) (lf 68727597867093) (lf 8043555114444149587984)))) (node (node (node (node (lf 1368199) (lf 8043483061248158040088) (lf 1368199) (lf 1368199)) (node (lf 11879686285) (lf 882794046778015752) (lf 11879686285) (lf 11879686285)) (node (lf 14966972615) (lf 1107962482066817036) (lf 14966972615) (lf 14966972615)) (lf 69827109511255)) (node (node (lf 1216014783430770703) (lf 9371864810638310735902) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16577454263) (lf 1044923634571608090) (lf 16577454263) (lf 16577454263)) (node (lf 16577650887) (lf 747682207786909722) (lf 16577650887) (lf 16577650887)) (lf 1056889)) (node (node (lf 14564139161) (lf 9298239971626505338924) (lf 14564139161) (lf 14564139161)) (node (lf 1056831) (lf 1157559258209747018) (lf 1056831) (lf 1056831)) (node (lf 761937) (lf 891803990382493734) (lf 761937) (lf 761937)) (lf 3195187)) (node (node (lf 125356406538405) (lf 8855365006862502707272) (lf 125356406538405) (lf 125356406538405)) (node (lf 114912455598217) (lf 8560172030501967134728) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478765) (lf 9003056054142271029322) (lf 68726792478765) (lf 68726792478765)) (lf 3408241))) (node (node (node (lf 110511187435657) (lf 9372080980121890029592) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564847) (lf 1157515273583230988) (lf 1564847) (lf 1564847)) (node (lf 14027448465) (lf 7453223274187839537166) (lf 14027448465) (lf 14027448465)) (lf 9372063017957162926262)) (node (node (lf 44531361898509) (lf 7379481348182792060968) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416524441) (lf 1157559255659610148) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 7453376403172240179226) (lf 14564270233) (lf 14564270233)) (lf 3178761)) (node (node (lf 120409073901723) (lf 9150485879449511854132) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 7305541231908302716936) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 8560199068592405823526) (lf 1712289) (lf 1712289)) (lf 3227973)) (node (node (lf 1035927981128999046) (lf 9371909871923351961676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1486246156383649867) (lf 5682236762817187397644) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 15503843503) (lf 3375481))) (node (node (node (lf 13624369291) (lf 9371846795140289593372) (lf 13624369291) (lf 13624369291)) (node (lf 11879686289) (lf 747686058359308302) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1044913185855258638) (lf 1744981) (lf 1744981)) (lf 8523849843)) (node (node (lf 18388238362) (lf 7896107275837910876200) (lf 18388238362) (lf 18388238362)) (node (lf 4094009373) (lf 108856349179937) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 7231871364596804927524) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 8117414157133615939724) (lf 9371873831031705026614) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358554284229) (lf 693629112761401352) (lf 125358554284229) (lf 125358554284229)) (node (lf 16577798375) (lf 1044946171204288562) (lf 16577798375) (lf 16577798375)) (lf 3293515)) (node (node (lf 128104984289447) (lf 9150666041026793046100) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 9002704739286475030540) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011328954544) (lf 7600743184681767469072))) (node (node (node (lf 95118293082253) (lf 6862972508620426952734) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 1157559254183215118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804037) (lf 1107963581578444814) (lf 14832804037) (lf 14832804037)) (lf 8389566557)) (node (node (lf 14429708423) (lf 9150666016837537234984) (lf 14429708423) (lf 14429708423)) (node (lf 4228309023) (lf 1157552660737228868) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 9002893903664964468772) (lf 6376054863) (lf 6376054863)) (lf 3178789)) (node (node (lf 1319071) (lf 9371864826031473524794) (lf 1319071) (lf 1319071)) (node (lf 44535120453701) (lf 747672308289945608) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598065704) (lf 9002920942854914785348) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162467)) (node (node (lf 11745468555) (lf 9372081028500401651824) (lf 11745468555) (lf 11745468555)) (node (lf 990904631520952460) (lf 76973062111244) (lf 990904631520952460) (lf 990904631520952460)) (lf 13724936103172250681428) (lf 7527109330774125920272)))) (node (node (node (node (lf 22541666230281) (lf 7379454317788934766616) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 909815644542287880) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 693632411296284686) (lf 5436465229) (lf 5436465229)) (lf 13798732086666477846614)) (node (node (lf 113809185431687) (lf 9150566932148176764958) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655833) (lf 84671053266970) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 891797393312727066) (lf 5973401625) (lf 5973401625)) (lf 2105593)) (node (node (lf 2080612379) (lf 7896026214343152943150) (lf 2080612379) (lf 2080612379)) (node (lf 1564857) (lf 141302814310504) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 1098969576328544294) (lf 1827033) (lf 1827033)) (lf 3391797)) (node (node (lf 1324087980348211239) (lf 8855401035659521736776) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035209) (lf 7453376393276635529224) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 9076897073632771997770) (lf 62129722466349) (lf 62129722466349)) (lf 3506545))) (node (node (node (lf 900803498022609030) (lf 9371657643955939688476) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719377) (lf 1157532865769537548) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 9076536752677232869390) (lf 16174948553) (lf 16174948553)) (lf 66528306077753)) (node (node (lf 82208726765350394861289480) (lf 8855256902879259574312) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124083) (lf 1157532867514368038) (lf 4094124083) (lf 4094124083)) (node (lf 6241869899) (lf 9076689881661633511450) (lf 6241869899) (lf 6241869899)) (lf 3178765)) (node (node (lf 981886983818403978) (lf 9372080995515052818484) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734412161093) (lf 5682236760618164142088) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 9076897053841562697766) (lf 1892581) (lf 1892581)) (lf 3162439)) (node (node (lf 31338833174565) (lf 9371927886321861476428) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813212455051) (lf 7305550241306580729868) (lf 113813212455051) (lf 113813212455051)) (lf 131956832059566) (lf 3473785))) (node (node (node (lf 42333143965709) (lf 8043708243428550230044) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 1157532865903755278) (lf 16174686353) (lf 16174686353)) (node (lf 1531287651155116117) (lf 8560172033800502018062) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 8389550171)) (node (node (lf 14295670941) (lf 9298059825442386935848) (lf 14295670941) (lf 14295670941)) (node (lf 12685107373) (lf 111061479538738) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 9076545771971115532324) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 10551960966121102983182) (lf 9298140897932261146678) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1468220762757857351) (lf 8559982879317617229832) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892551) (lf 127550597431346) (lf 1892551) (lf 1892551)) (lf 3359055)) (node (node (lf 97318121808009) (lf 9150666042126304673878) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114897932) (lf 7305649320498383061004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852679219) (lf 8043483056850111528976))) (node (node (node (lf 774704907479523466) (lf 9297978755151535980574) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685058213) (lf 747686059164614682) (lf 12685058213) (lf 12685058213)) (node (lf 65427317907527) (lf 7231862351899992031258) (lf 65427317907527) (lf 65427317907527)) (lf 114852675792886373586534460)) (node (node (lf 117658348617862) (lf 9372062974519473537064) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819325111) (lf 1157536168196784198) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 891802893421166628) (lf 8523603999) (lf 8523603999)) (lf 3309861)) (node (node (lf 1351717) (lf 9150548933142830039098) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 8560036922513145774088) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 1098986069003436100) (lf 132506789159081) (lf 132506789159081)) (lf 3309923)) (node (node (lf 12483674284) (lf 141300800765985) (lf 12483674284) (lf 12483674284)) (node (lf 52232104534087) (lf 8560172032700990390284) (lf 52232104534087) (lf 52232104534087)) (lf 134706483601589) (lf 7600959357463881646096))))) (node (node (node (node (node (lf 9597689991) (lf 9371864802941729341456) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 725157614459142152) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858300559) (lf 9002902897670079692812) (lf 114912858300559) (lf 114912858300559)) (lf 9298276040563618513076)) (node (node (lf 1171471) (lf 8855274911780210950174) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 1157532866709061658) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 9002749782979330211866) (lf 14564384967) (lf 14564384967)) (lf 2089087)) (node (node (lf 1261056277933719577) (lf 7600977387255553949740) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819292319) (lf 1107994370789785670) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 9002920925262728740900) (lf 14967038159) (lf 14967038159)) (lf 3309863)) (node (node (lf 160532187676709) (lf 9150666026733141884986) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502125765) (lf 909801896485994504) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579047833768) (lf 9002920943954426413126) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342697))) (node (node (node (lf 1188989886728896521) (lf 7600959361861928157208) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702695) (lf 1098966828892192776) (lf 11879702695) (lf 11879702695)) (node (lf 5436448785) (lf 693632415188598798) (lf 5436448785) (lf 5436448785)) (lf 140204444672183)) (node (node (lf 7600842263877932630150) (lf 9372026940224896368670) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 747687708901818404) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 1107970178647736346) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 87421711769739) (lf 9150548926545760272430) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548465) (lf 141303619682412) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 882796793678037030) (lf 1810641) (lf 1810641)) (lf 3408193)) (node (node (lf 96218610196615) (lf 9372026963314640552008) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769480) (lf 8560199052099731406856) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13429788191944845393964) (lf 3309941))) (node (node (node (lf 10403029131) (lf 7527109337371195686940) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 1157559254048997388) (lf 7583703081) (lf 7583703081)) (node (lf 16309215445) (lf 8560036925811680657422) (lf 16309215445) (lf 16309215445)) (lf 136905775456473)) (node (node (lf 114908697059465) (lf 8043618178033072422952) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107355) (lf 1157552658723962918) (lf 12685107355) (lf 12685107355)) (node (lf 14832853147) (lf 1044919783193903130) (lf 14832853147) (lf 14832853147)) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 9371783759039157452854) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521466949) (lf 7453124191697502322696) (lf 178126521466949) (lf 178126521466949)) (node (lf 15638241477) (lf 1098986069003108402) (lf 15638241477) (lf 15638241477)) (lf 3342663)) (node (node (lf 26940786647049) (lf 9372062994310682837068) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860459298954) (lf 6125012663782550487052) (lf 119860459298954) (lf 119860459298954)) (lf 13577380161132188991536) (lf 3244411))) (node (node (node (lf 1207006484530167821) (lf 9298140883638609985564) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7717953587) (lf 1157552657113350158) (lf 7717953587) (lf 7717953587)) (node (lf 14832804037) (lf 891790798793261070) (lf 14832804037) (lf 14832804037)) (lf 8523571259)) (node (node (lf 14228553884) (lf 9150512894450206359592) (lf 14228553884) (lf 14228553884)) (node (lf 16980091061) (lf 141303619682354) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 90167201644580) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 12819095695) (lf 9372080996614564446262) (lf 12819095695) (lf 12819095695)) (node (lf 113812943986823) (lf 738665109035188232) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 7453376426261984362564) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 6789194545579406164104) (lf 9298239996915272777818) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849485) (lf 7305658327697637818380) (lf 121509793849485) (lf 121509793849485)) (lf 2007283) (lf 8043492064049366286352)))) (node (node (node (node (lf 1171591) (lf 9372062961325334003728) (lf 1171591) (lf 1171591)) (node (lf 11068532865974057410572) (lf 74770146402312) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13893198023) (lf 9076707888363561631756) (lf 13893198023) (lf 13893198023)) (lf 9298276040562678857908)) (node (node (lf 43433863667727) (lf 7600959365160463040542) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 909815645750247450) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 7305658335394219212826) (lf 16577650887) (lf 16577650887)) (lf 2105473)) (node (node (lf 1515673) (lf 9298077842039919706156) (lf 1515673) (lf 1515673)) (node (lf 516157) (lf 1044946172882255946) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 1107975676206350372) (lf 14966972575) (lf 14966972575)) (lf 3506473)) (node (node (lf 125906229502117) (lf 9372062984415078187066) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 1107960283043086344) (lf 128107668906183) (lf 128107668906183)) (node (lf 876619) (lf 1098987168515063878) (lf 876619) (lf 876619)) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 9371864807339775852568) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419407) (lf 725164211797442572) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 738668407570071566) (lf 14027448525) (lf 14027448525)) (lf 9372063017957968363702)) (node (node (lf 1187857) (lf 6862963506918730334248) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 1157536165915082788) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 882790196608270362) (lf 14564368585) (lf 14564368585)) (lf 3482023)) (node (node (lf 120409073885339) (lf 9372062977818008420398) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 5682227753418909384712) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 8560181054193896308774) (lf 2105561) (lf 2105561)) (lf 3547567)) (node (node (lf 819750800968704134) (lf 8043708269816829296716) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 58829174317131) (lf 1044909887589253128) (lf 58829174317131) (lf 58829174317131)) (lf 16174932143) (lf 3277175))) (node (node (node (lf 1171595) (lf 9150422815860589019164) (lf 1171595) (lf 1171595)) (node (lf 11879702673) (lf 1157509776159227918) (lf 11879702673) (lf 11879702673)) (node (lf 16242098388) (lf 882783596854001678) (lf 16242098388) (lf 16242098388)) (lf 9445854497302812229816)) (node (node (lf 7674638256168252850312) (lf 9371783751342576058408) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 1157560355305472038) (lf 4094124061) (lf 4094124061)) (node (lf 14698504347) (lf 1107970178648211482) (lf 14698504347) (lf 14698504347)) (lf 3440913)) (node (node (lf 14832345243) (lf 9371846809433940754486) (lf 14832345243) (lf 14832345243)) (node (lf 1026937276964864197) (lf 9076437670186895654920) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15369543845) (lf 108858899480626) (lf 15369543845) (lf 15369543845)) (lf 3162443)) (node (node (lf 101716168335525) (lf 9150666037728258162766) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162635) (lf 7453178237092054122508) (lf 59928820162635) (lf 59928820162635)) (lf 16175145169) (lf 3359103))) (node (node (node (lf 95118293049483) (lf 9372062967922403770396) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 1098956382188871694) (lf 1482805) (lf 1482805)) (node (lf 1745093) (lf 9003056021156922195982) (lf 1745093) (lf 1745093)) (lf 13946297028757492023354)) (node (node (lf 12282175623) (lf 9150566937645734903848) (lf 12282175623) (lf 12282175623)) (node (lf 4228341815) (lf 1157536168062566468) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 7453367401470543560740) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 270365) (lf 7600977394952135344186) (lf 270365) (lf 270365)) (node (lf 1035945575462789254) (lf 8560027915313891016712) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500509225) (lf 9076689904751377694788) (lf 66527500509225) (lf 66527500509225)) (lf 3490145)) (node (node (lf 8560118009301034123400) (lf 9372081016405773746266) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8117504253868195217548) (lf 891789696731332620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867061) (lf 7379481334988652527632)))) (node (node (node (node (lf 1630343) (lf 6862900447727854010392) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 1157532865501102088) (lf 12684992677) (lf 12684992677)) (node (lf 122609439662223) (lf 9076897039547911536652) (lf 122609439662223) (lf 122609439662223)) (lf 69827109511223)) (node (node (lf 87420906365067) (lf 8043708244528061857822) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577388711) (lf 1157552657918656538) (lf 16577388711) (lf 16577388711)) (node (lf 5973401685) (lf 9002758790178584969242) (lf 5973401685) (lf 5973401685)) (lf 1056881)) (node (node (lf 12416393353) (lf 9372026947921477763116) (lf 12416393353) (lf 12416393353)) (node (lf 466993) (lf 1107996566926999585) (lf 466993) (lf 466993)) (node (lf 729169) (lf 909818389160411174) (lf 729169) (lf 729169)) (lf 3277107)) (node (node (lf 125356406571173) (lf 9150512912042392404040) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107668906181) (lf 882780301003620360) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930564993069) (lf 9076843030437243453514) (lf 59930564993069) (lf 59930564993069)) (lf 3441009))) (node (node (node (lf 110512261177481) (lf 6862900449926877265948) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433743) (lf 1157516373094875148) (lf 1433743) (lf 1433743)) (node (lf 14027432137) (lf 8560027918612425900046) (lf 14027432137) (lf 14027432137)) (lf 9372058511608756486326)) (node (node (lf 26939175854089) (lf 8855220874082240544808) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622825) (lf 1157560355171254308) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 8560181047596826542106) (lf 16711884953) (lf 16711884953)) (lf 3211529)) (node (node (lf 837756402579759242) (lf 9298077846437966217268) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105505) (lf 7453115184498247565320) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 909818391442309158) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260741)) (node (node (lf 1035927981531652230) (lf 8855419052257054507084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486246157188956235) (lf 6124958620587021942796) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 17114456239) (lf 3408249))) (node (node (node (lf 1663115) (lf 8043699236229295472668) (lf 1663115) (lf 1663115)) (node (lf 16174686381) (lf 1157516373229092878) (lf 16174686381) (lf 16174686381)) (node (lf 64327403610181) (lf 78072573739022) (lf 64327403610181) (lf 64327403610181)) (lf 8523849835)) (node (node (lf 12147990681) (lf 8043681228427855724584) (lf 12147990681) (lf 12147990681)) (node (lf 8389107757) (lf 108862456250418) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 7305658340891777351716) (lf 6241869853) (lf 6241869853)) (lf 3522835)) (node (node (lf 1302559) (lf 9371900852629469298742) (lf 1302559) (lf 1302559)) (node (lf 125358554316997) (lf 7231817306008113594376) (lf 125358554316997) (lf 125358554316997)) (node (lf 15638257863) (lf 111057922768946) (lf 15638257863) (lf 15638257863)) (lf 3342667)) (node (node (lf 101716168335497) (lf 9372026969911710318676) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 9076491715581447454732) (lf 59929625469003) (lf 59929625469003)) (lf 1990771) (lf 6862891436130552741904))) (node (node (node (lf 112710479126669) (lf 7379481342685233922078) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136882) (lf 1157560353694859278) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443416773) (lf 9076897040647423164430) (lf 16443416773) (lf 16443416773)) (lf 8389566525)) (node (node (lf 14429905055) (lf 9298239969427482083368) (lf 14429905055) (lf 14429905055)) (node (lf 8523341879) (lf 141300398391364) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 9076680879959936892964) (lf 6376054815) (lf 6376054815)) (lf 3195173)) (node (node (lf 1319069) (lf 8043708259921224646714) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 7231871349203642138632) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608430249) (lf 9076707919149887209540) (lf 128108608430249) (lf 128108608430249)) (lf 3195235)) (node (node (lf 12550774923) (lf 9372081032898448162936) (lf 12550774923) (lf 12550774923)) (node (lf 990906280989720716) (lf 1098955282677383180) (lf 990906280989720716) (lf 990906280989720716)) (lf 13724936103172250681396) (lf 8043618164838932889616)))) (node (node (node (node (lf 40133852274697) (lf 9371702677753190219800) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 1157536164036034568) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 7231817309306648477710) (lf 7583965263) (lf 7583965263)) (lf 13798732086666477846582)) (node (node (lf 96217938927759) (lf 9298140884738121613342) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 141297579819034) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 909811792090644506) (lf 5973385289) (lf 5973385289)) (lf 2105585)) (node (node (lf 32437673631771) (lf 9150404811357684154414) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 1099005863232700520) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 1107976775717503014) (lf 1827025) (lf 1827025)) (lf 3424565)) (node (node (lf 161631296618535) (lf 9150548940839411433544) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443769540) (lf 8560181037701221892104) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 1108013059601694824) (lf 68726792233005) (lf 68726792233005)) (lf 3539313))) (node (node (node (lf 900812294115631238) (lf 9371702679952213475356) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583703087) (lf 1157533965281181708) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 747675606824828942) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445950943288)) (node (node (lf 82209907429036952849072140) (lf 9150404808059149271080) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124059) (lf 891803996489564198) (lf 4094124059) (lf 4094124059)) (node (lf 6241869851) (lf 8560199061995336056858) (lf 6241869851) (lf 6241869851)) (lf 3293453)) (node (node (lf 1286173) (lf 7379535399074901999670) (lf 1286173) (lf 1286173)) (node (lf 1459212463857270853) (lf 6051171642093026263048) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990885) (lf 891820483057057842) (lf 1990885) (lf 1990885)) (lf 3211591)) (node (node (lf 22542605918217) (lf 9150666036628746534988) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221707) (lf 8559928838321111941132) (lf 120410282221707) (lf 120410282221707)) (lf 139654084542638) (lf 3506553))) (node (node (node (lf 42334217707533) (lf 8043744272225569259548) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 891801246435426318) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711230532) (lf 882783599538503694) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8389484603)) (node (node (lf 12080873624) (lf 9371846801737359360040) (lf 12080873624) (lf 12080873624)) (node (lf 12685107357) (lf 141300800766002) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 882795691481907236) (lf 6241755165) (lf 6241755165)) (lf 3473689)) (node (node (lf 10551960982613844549658) (lf 9150666024534118629430) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 179225630408775) (lf 693629116653715464) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892519) (lf 1099005860212703282) (lf 1892519) (lf 1892519)) (lf 3375445)) (node (node (lf 128104984289445) (lf 9372026971011221946454) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082885) (lf 7453223273088327909388) (lf 114912724082885) (lf 114912724082885)) (lf 974963) (lf 6862900443329807499280))) (node (node (node (lf 918820095555379338) (lf 9371765731446508404766) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443220149) (lf 1157516374034399258) (lf 16443220149) (lf 16443220149)) (node (lf 1540295950055702615) (lf 7305649328194964455450) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 140754468896988)) (node (node (lf 117659959279768) (lf 9372080988917983051816) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819325103) (lf 1044943976006484038) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 9002902910864219226148) (lf 14967070935) (lf 14967070935)) (lf 3326245)) (node (node (lf 29140078370853) (lf 8855419042361449857082) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 747672312182259720) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063176) (lf 1107993268392394820) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342691)) (node (node (lf 11678351498) (lf 141302814277665) (lf 11678351498) (lf 11678351498)) (node (lf 43435743043599) (lf 9002893890470824935436) (lf 43435743043599) (lf 43435743043599)) (lf 136905641205973) (lf 9150485859658302554128))))) (node (node (node (node (node (lf 1122439) (lf 8043708236831480463376) (lf 1122439) (lf 1122439)) (node (lf 59927477723173) (lf 725164211529007112) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448519) (lf 8560199054298754662412) (lf 14027448519) (lf 14027448519)) (lf 9298276040563618382004)) (node (node (lf 25840603766799) (lf 9150422816960100646942) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 891801247240732698) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038151) (lf 9076536759274302636058) (lf 14967038151) (lf 14967038151)) (lf 8523800671)) (node (node (lf 10330573028833030774792) (lf 8043699245025388494892) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 1157560357452955718) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 9076707901557701165092) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 99517413531813) (lf 9298239979323086733370) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 1044909887320375304) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 9076707920249398837318) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178861))) (node (node (node (lf 1188989886728962057) (lf 9371846792941266337816) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702671) (lf 1157559253780561928) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 9002704740385986658318) (lf 7583965257) (lf 7583965257)) (lf 136905775308983)) (node (node (lf 7600842271574581174410) (lf 9298275992726942973982) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639157) (lf 90170758414372) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 7305793443383040573466) (lf 14564384969) (lf 14564384969)) (lf 3350935)) (node (node (lf 102815008792731) (lf 9371909855430677545006) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548449) (lf 141303753916524) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 9002893904764476096550) (lf 2105565) (lf 2105565)) (lf 3440961)) (node (node (lf 127004935774343) (lf 9298276015816687157320) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443753096) (lf 909801898767892488) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175128751) (lf 3342709))) (node (node (node (lf 1155211) (lf 7600896313666168111132) (lf 1155211) (lf 1155211)) (node (lf 7583703057) (lf 1107962482805096460) (lf 7583703057) (lf 7583703057)) (node (lf 16309248213) (lf 747675610717143054) (lf 16309248213) (lf 16309248213)) (lf 136904835801273)) (node (node (lf 6493974569610265067656) (lf 8855274917277769089064) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819325083) (lf 141298385125414) (lf 12819325083) (lf 12819325083)) (node (lf 14967070923) (lf 9003056027753991962650) (lf 14967070923) (lf 14967070923)) (lf 3326223)) (node (node (lf 10478164998020239958028) (lf 8855337975369133785142) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111747322053) (lf 8559928836122088685576) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 1107993268392067122) (lf 15638241445) (lf 15638241445)) (lf 3375433)) (node (node (lf 57727112224777) (lf 9372081008709192351820) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593516682) (lf 693631311784656908) (lf 119860593516682) (lf 119860593516682)) (lf 13577380161132188794928) (lf 3277179))) (node (node (node (lf 86321394720907) (lf 9371927859933582409756) (lf 86321394720907) (lf 86321394720907)) (node (lf 3959873587) (lf 78072573599758) (lf 3959873587) (lf 3959873587)) (node (lf 16443482325) (lf 9002902898769591320590) (lf 16443482325) (lf 16443482325)) (lf 7718264891)) (node (node (lf 10671562887) (lf 8855401018067335692328) (lf 10671562887) (lf 10671562887)) (node (lf 12684992669) (lf 141303753916466) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 1098968476816916516) (lf 14832853149) (lf 14832853149)) (lf 3440925)) (node (node (lf 8191210140627843104910) (lf 8855337977568157040698) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118210990497927) (lf 7231862342004387381256) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 8560181070686570725444) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 8560118009301034123428) (lf 9372026973210245202010) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 7453232280287582666764) (lf 114912724033677) (lf 114912724033677)) (lf 2023667) (lf 9297870661063897497616)))) (node (node (node (node (lf 11208351879) (lf 9372080975723843518480) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 88519813251080) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 1044912086612508684) (lf 14966972619) (lf 14966972619)) (lf 2023543)) (node (node (lf 1216014782356914191) (lf 9150485867354883948574) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16577405111) (lf 909811795781828634) (lf 16577405111) (lf 16577405111)) (node (lf 1761479) (lf 7453232287984164061210) (lf 1761479) (lf 1761479)) (lf 1056895)) (node (node (lf 1777817) (lf 9371864818334892130348) (lf 1777817) (lf 1777817)) (node (lf 516153) (lf 1157552661139882058) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 9076897052742051069988) (lf 17114587295) (lf 17114587295)) (lf 3522857)) (node (node (lf 98967590600869) (lf 9372080998813587701818) (lf 98967590600869) (lf 98967590600869)) (node (lf 128106595147913) (lf 7305793433487435923464) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 1107994367904022598) (lf 68727060930667) (lf 68727060930667)) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 9372026936926361485336) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433767) (lf 1157509776025010188) (lf 1433767) (lf 1433767)) (node (lf 14027448521) (lf 7231862345302922264590) (lf 14027448521) (lf 14027448521)) (lf 9372063017957968232630)) (node (node (lf 9346855575561) (lf 7379472340983537303592) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 1157552658589745188) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 9002893898167406329882) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 102815008776331) (lf 9372080992216517935150) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105529) (lf 630578717978099720) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 891803992932794406) (lf 1777825) (lf 1777825)) (lf 3178821)) (node (node (lf 1035927981531660455) (lf 9371900864724097204300) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175328519692063703115) (lf 1098953083654602760) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 17114652879) (lf 3309943))) (node (node (node (lf 13624270987) (lf 9297996768450533867548) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 738678859104550926) (lf 16174686383) (lf 16174686383)) (node (lf 16242131156) (lf 891790796242960398) (lf 16242131156) (lf 16242131156)) (lf 9445854497302006923448)) (node (node (lf 7674638256168252833928) (lf 7527172394363048755240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074925) (lf 107762944606258) (lf 4094074925) (lf 4094074925)) (node (lf 999920078253801626) (lf 9076897047244492931098) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457297)) (node (node (lf 12684861581) (lf 9371864823832450269238) (lf 12684861581) (lf 12684861581)) (node (lf 116561924391109) (lf 6051225685288554807304) (lf 116561924391109) (lf 116561924391109)) (node (lf 1099005867796758692) (lf 1098987168514752562) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3195211)) (node (node (lf 92919941079177) (lf 9372026966613175435342) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458688581) (lf 8559982881516640485388) (lf 51132458688581) (lf 51132458688581)) (lf 16175145137) (lf 3383707))) (node (node (node (lf 112710479093899) (lf 9372080982320913285148) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412517) (lf 1098966829294845966) (lf 64324987412517) (lf 64324987412517)) (node (lf 2007253) (lf 9076842997451894620174) (lf 2007253) (lf 2007253)) (lf 13946306035956746764346)) (node (node (lf 14429659271) (lf 9298140890235679752232) (lf 14429659271) (lf 14429659271)) (node (lf 4228341791) (lf 1044942872669356065) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 8560172045895129923620) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 270361) (lf 8043699252721969889338) (lf 270361) (lf 270361)) (node (lf 1035945575865442438) (lf 738665112927502344) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621361844068098120) (lf 8560199085085080240196) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3514795)) (node (node (lf 8560118009301034107016) (lf 9298276037806919712880) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 936861435992506508) (lf 909804095509250060) (lf 936861435992506508) (lf 936861435992506508)) (lf 66528305913909) (lf 7527055287578597376016)))) (node (node (node (node (lf 13356032135) (lf 8043492068447412797464) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 891801246032773128) (lf 11611185293) (lf 11611185293)) (node (lf 13893165199) (lf 6051225688587089690638) (lf 13893165199) (lf 13893165199)) (lf 66528440148023)) (node (node (lf 96216999387275) (lf 9298086841542593069086) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974287311014) (lf 84669643366426) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 9076545766473557393434) (lf 5973401673) (lf 5973401673)) (lf 2105599)) (node (node (lf 14563877001) (lf 9298276000423524368428) (lf 14563877001) (lf 14563877001)) (node (lf 96718788214909369626001440) (lf 1107996567665557578) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 1044926379994791974) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309875)) (node (node (lf 1368103) (lf 9150539933640156676168) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 9002893888271801679880) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 1098989367538319434) (lf 68727060930637) (lf 68727060930637)) (lf 3457393))) (node (node (node (lf 110512261243017) (lf 8043492070646436053020) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 88520081686540) (lf 12819226791) (lf 12819226791)) (node (lf 16174948557) (lf 738668411462385678) (lf 16174948557) (lf 16174948557)) (lf 2039929)) (node (node (lf 44531361898505) (lf 9150368779262130241576) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622809) (lf 91270270042150) (lf 16711622809) (lf 16711622809)) (node (lf 9150562459341049888920) (lf 891797395863027738) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293449)) (node (node (lf 981871590655615114) (lf 9371864822732938641460) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9445588753034933305504) (lf 630578721870413832) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 942187) (lf 9002920926362240368678) (lf 942187) (lf 942187)) (lf 3293509)) (node (node (lf 1384489) (lf 9150566957436944203852) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972619) (lf 639588116256112652) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 139654084739278) (lf 3424633))) (node (node (node (lf 1155085) (lf 9298077833243826683932) (lf 1155085) (lf 1155085)) (node (lf 11879653521) (lf 88520215904270) (lf 11879653521) (lf 11879653521)) (node (lf 64327672045637) (lf 1098956382189010958) (lf 64327672045637) (lf 64327672045637)) (lf 8523849819)) (node (node (lf 14295474329) (lf 8855337967672552390696) (lf 14295474329) (lf 14295474329)) (node (lf 8389107741) (lf 108860308766770) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 7453232293481722200100) (lf 6241820749) (lf 6241820749)) (lf 3375385)) (node (node (lf 34636696870927) (lf 9371909859828724056118) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 7305604282303086018568) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1098989367538040882) (lf 15638257831) (lf 15638257831)) (lf 3391821)) (node (node (lf 128105521160359) (lf 9298276022413756923988) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710733) (lf 738667308058443788) (lf 59928551710733) (lf 59928551710733)) (lf 7986913395) (lf 7526974222785304559632))) (node (node (node (lf 112711552868493) (lf 8043564129339985739806) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136868) (lf 738678859909857306) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1761367) (lf 6125057707475405668378) (lf 1761367) (lf 1761367)) (lf 8389501021)) (node (node (lf 14429905031) (lf 9372026945722454507560) (lf 14429905031) (lf 14429905031)) (node (lf 4228243487) (lf 1157559257807093828) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 7453376408669798318116) (lf 8523604047) (lf 8523604047)) (lf 3227941)) (node (node (lf 1319065) (lf 8855392020763685584954) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 7305658325498614562824) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 1044942872938086468) (lf 136904835899561) (lf 136904835899561)) (lf 3228003)) (node (node (lf 12550791307) (lf 88521021857818) (lf 12550791307) (lf 12550791307)) (node (lf 1695823) (lf 7305793435686459179020) (lf 1695823) (lf 1695823)) (lf 13724918087124272185396) (lf 9297996761853464100880)))) (node (node (node (node (lf 40134926016521) (lf 9371765728147973521432) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 1044923633363648520) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 7305604285601620901902) (lf 5436465169) (lf 5436465169)) (lf 13798705064518622036022)) (node (node (lf 113811198713999) (lf 9371927861033094037534) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 1098966830100152346) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 1044919782925025306) (lf 8120901717) (lf 8120901717)) (lf 3187075)) (node (node (lf 50029859676187) (lf 7600959373956556062766) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 1157559260223012968) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 7305793449980110340134) (lf 2105567) (lf 2105567)) (lf 3473717)) (node (node (lf 161631833489447) (lf 9371909869724328706120) (lf 161631833489447) (lf 161631833489447)) (node (lf 7969930299079227113608) (lf 891787500258377736) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13429788193594314408012) (lf 3178869))) (node (node (node (lf 900812294652502150) (lf 6715398554930970476572) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288702993) (lf 1157536164304470028) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 7231871352502177021966) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445950812216)) (node (node (lf 82209907429036952849072136) (lf 9371765736944066543656) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341811) (lf 1157533967026012198) (lf 4228341811) (lf 4228341811)) (node (lf 6376087579) (lf 909811794372542490) (lf 6376087579) (lf 6376087579)) (lf 3326221)) (node (node (lf 10478020867438799962124) (lf 8043618185729653817398) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459212463857270853) (lf 6124958618387998687240) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990887) (lf 909834881834975282) (lf 1990887) (lf 1990887)) (lf 3227975)) (node (node (lf 57727112241189) (lf 9298239989218691383372) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 639588120148426764) (lf 120410416439435) (lf 120410416439435)) (lf 139653413453998) (lf 3539321))) (node (node (node (lf 42334217805837) (lf 8855401011470265925660) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 1157533965415399438) (lf 3691421747) (lf 3691421747)) (node (lf 14564368581) (lf 9002893891570336563214) (lf 14564368581) (lf 14564368581)) (lf 8389353531)) (node (node (lf 14228357272) (lf 9298077839840896450600) (lf 14228357272) (lf 14228357272)) (node (lf 16980091067) (lf 141302814277682) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 891802890870865956) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 86441664369572614550798350) (lf 9372026953419035902006) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167279687) (lf 9002704737087451774984) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577781959) (lf 134148204101682) (lf 16577781959) (lf 16577781959)) (lf 3391829)) (node (node (lf 101716168319113) (lf 9298276023513268551766) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 738667311950757900) (lf 114912724082829) (lf 114912724082829)) (lf 7986896947) (lf 7379409277394614468624))) (node (node (node (lf 918828891648401546) (lf 7527109338470707314718) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443154597) (lf 88521021210650) (lf 16443154597) (lf 16443154597)) (node (lf 14564384967) (lf 7453223280784909303834) (lf 14564384967) (lf 14564384967)) (lf 140754468896956)) (node (node (lf 117659959230598) (lf 9371765739143089799212) (lf 117659959230598) (lf 117659959230598)) (node (lf 12819325087) (lf 1157552660871446598) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 9076689887159191650340) (lf 14967070927) (lf 14967070927)) (lf 3162407)) (node (node (lf 1315079681447624741) (lf 9150566947541339553850) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 9002758780282980319240) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063144) (lf 9076897070334237114436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178857)) (node (node (lf 12483657866) (lf 17247862817) (lf 12483657866) (lf 12483657866)) (node (lf 12322848423588720623630) (lf 7453376395475658784780) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 136905641074869) (lf 7600977371862391160848))))))
set_option maxRecDepth 524288 in
private def p30664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1832759c6990d2e259434d896312aa17ac34e895f06660ca45218a450b32183447f818704393ac634b869d12be10ac34d8963094605bc757c0571d5b030474fc6cd1d371aac083c6db020d171634b869d12be1a644b285310a4e17142cc859711fe253c7558e9f1d360fd402b807700f21fc44218171048e137c16b8e990d961aa437281469d571a5c34e895f0d3225942cb894f0b3223fc34d896306660cbc19482a305423a8445f8931030e395410e80131d5301c40014e9f8d2e1a6c4b18955093e1a644b285eb0d3a257c2e28597129e166447f868d06660ca432187b70d561b3474f8a211d1e289c3f88543048e18343018e990a7e08740c3857e9d3f1a5c34d896312aa127c34c89650bd61a3432187bb0d5a1c2c3db86ab0d9a1a744af85c50b2e253c2cc88ff0a62149c19983291d3a3a641fa821d06920e640bd8b1f039218340c388be9d33015c03b87f102e23a622e2c6970d36258c34e895f0d3225943468a231d3a17143ca86ab0f6e3a8474f89550bd6127c3214e9f8d2e1a6c4b18a231d422c6c1c7839915ea2c041b884531d3e1264753c35f1d4b0d0c751cdc10e753a8615182a5117e00dc40f4e9f94461a5c34e895f1d3a17143ca86ab0f6e1b6c4ff869b12c61a644b2868d0c8617b449881071d25171634b869d12be1a342e24e9d848a091c45f80350fe13a6e34b869d12be1a644b28347129e165c511839916353a6621580c09d2f1b640824e9585ae137c321867b0f6a1f2c3e44e9381b2207a747c531066a0ccc7474e919bc215fa747c077019d3a362f5849f09b2190c22d876d0f693a2e2a8857e9d131ce4743cdef03093a162f28dd69d07382c0cf47378df61bf63b287368d4f2abc579817f0dfa1a9c1a24e81868e0e724a2c6990d2e259434d896312aa17ac34e895f0ace25342b488bf00622512370c6b10dc139fe0c381e69cfb012c6dd4e7b88ea180a73cc95309f221f273bc4df028d39d61a08e738a721cbc738c7c10ee525167378335128a3944736c04d000525165508a450d2e149c194833502a6210c298833310fa03e408e810b128a033c73687f1009a016405181f111fd39be02880029cdb29cc34b8531066a0ccc51380cd015e1fc2735c32906420b224dbc69d0d3626dc2cb89e29cd3156c1b74e67808a000a6e7c3d31b9d1ace3e086b29bff1c1c6ff835e9ccb123c1b74e63802a0dba730c04b0005397e13f86049cbb1a5c28585349cb7139c09581529cb30bfc09781669caf13542778e349cab09440c381e48e4f1a4c24c84ef0a2d0bc624c8693053a0bc430b83170c8238dc3934e49886a392271ace35028d0b2e0f681eb04a20b2a729c6970b713946190851f02cd393e2a283549c8705d42738e429c9b1c6c13b4e4b8a8e064a724c347073d390e27f8534923f10bc27f8e43123e14d41dc84ad06a9174e34e843b0ba5391e0d281e4947328e451d83369c8b1a742e94e4389c2138c1aa4e418772106271ec725062d247e2178e3d0a692236267844a90eb2234045808910e922364468087123d38fe0c381ee9c7b0e1420c463386ca000a317c62f0a7e18ca71dc04500f538e635887709c6f1aac3db4e358a2e1b943e5876884170c5c105872505db1f2c388425d85da0972718c17509da01e40a9476d8f961d7a3acc6af0eda145a165c54b03290a663b7875884e31f3c3e6425d85960a6412e83171c6209c2719c1ed002e0e92718c71b0f961c92717c017073d38b62a283529c57127c22e4a3388ea0a02518c25105c2061c5198a31066d38a60a382770dce1ee438e4e2785c20a02712c0170005388e13c81cd0325379e29c8de70339387e16b8e1e8e0715642a046c381261c0c3d586c28d131a3c27b86889c431a3c3444e1f8d22137c18b81470e4a38763e586e49c3711b42274e198f961e4a70bc7ab0f893856023821700f51e1e3e087869c2709fc0ca4e118ab218c2463c531066a0ccc03b80ca91831a7434d88c91182159c4634dbd8bce36f26fbcdf706b9383e3b287429c1b15b41af4e0b9bba1bfa704c10b01bd381e236844c93b71a7434d89da8d4f1a9c39c4e059b920d72701c6a70e0d380638383611bff1a9c3a246c18f861b026fdcdfb15cd37f62478015020137ee0688aa2956b06dc0df8191156937c61fe8df09bf31a7434d857d0afe0dc40db835d033a37de3a187650e0937d62a8857c9be70344544495d8d3a1a6c2b5856d12b9276e2b5856d13b537c62c58dd39ba614e23a8c7ab0ea137be35386fc9bdb0f8c1aa4deb800e000a6f4c5391bcf1c043e187749bcb06fc0c14dbd8d361a5c6de4de387ae376a6f0c53b0d3a1a6c298852d0aaa0e7c2c34ddf9b461c4a6eec7c10de51aee3e086ba9bb7162c6ecc6a5076936966d287509baf1a6c34c846f0c051c563c787149bab00b4066492d8c3224b26e9c77b0ea60eda6e8c3d11b9f0ed46e1cdc306811d4e3b287529b9b2ab40df8b0e8d4b1d4c29c86a50ef5372e1b08dc99b561d3a6e3c3d11b8b0ed41a28dc38e9a37063e0872e9b7f1a6c34b848d0c5536f6248862a9b7700340014db9808636de00280029b6b010c0014db387a20d126d8c5d70a7136be29c83611b5b1dd46d5c7c30e791a8e35187778eee14e26d4c6a10e0206826d3c48f08a136963d587769b471f0c3804da18d3a1a5c11785b89b3f109c122856b0b91) (ReplayFast.packedGroup 6 0x128434e895f0f6e1d2403b87f1048e3a7c74c47498f6e1a5c34d89630d32259435385ed1262056440f82a50d3a257c04e894d0ace128421385310a4e0ccc19483f5043a0ce40bd8187070222fc3a5824503921ac438746a78d2e1a6c4b18159103e0a94353869d12be02744a685670942109c34c89650d1a14c42938b250c86165c3dd894f0d5a1d243db83810eae0ce41fa47b78d2e056440f809d129a006400e8e8f0fe105662e286970d3a257c34d8963013a25342b384a10d3225943468333065221f43db80d901ae24c442182d10542190c0ac87b5043a1aa40bd8e4c8f6f171434b869b12c61a643db896490fb1a9c2e286970d3a257c34d89630d32259447f8599164a1ede2f680d912611a9e2e286970d3a257c34d8963013a25342b384270d32259434685e90d4e150c2be853f0c0a1edc47f82410b320b542e587930d521f2433d84df01b6210a3dbc6a70a861a6c34c869d013a15f429f86050aae161c2f485c50d2e0ccc19783291caa061c00c821d1d261d5e02b86970d3a257c34d8963013a25342b384a1084e1a3415286430f6e1aac0ac816f0d9a210c03987f1048e03020acc0570d2e1a744af869b12c602744a6856709421a644b2868d1d2a05642cb87f100ee253a353c5e90b8a114c34b869d12be1a6c4b1809d129a159c250869912ca14c42938b1b0b32165c47f894f0eae0fd402b807700f21fc4421815905460a8445f8931030e1a9a3abc4750b8b1a5c34e895f0d36258c04e894d0ace1a644b289550bd617141a98e2d0a922c7a2e2c6990d2e259434d896312aa17ac34e895f013a25342b385310a4e0cbc0cd894f07d60fd402480570b8a15e4592859911fe01dc03c87f110863abc15182a5054222fc40f8931000600bc0098e548b8b149c29886970d32259434e895f013a25340cd894f07ea015c1f580490d36258c2b38333065e2c6c2cc88ff00ee01e43f888431d5e0a8c15282a1117e207c498818703de00bc00145798d3a1a6c34c85430c0614fc2be419b8b2e0cec57a409d8d2e1a6c4b1869d12be1a644b285310a5a171400c819b129e165c04e89550bd62c9426d83a70a860cfa26dc54906a9027634b869d12be066c4a784230d3225942cb84db0b8a006434d89630d1a14c42968579067202741d2856510fa255c3f882470b961e4c354875707b6016c42180db08ea24c42f68b2492af1a5c34e85c50032254e29883350666033404c809b0b7921f629885c5003214b404e83a50aca15e419c86970d3a257c0cd894f08461a644b2859709b61a3419a833312a6015c1ed87570d521e4c2e582470fe236d4066409d8af20ce434b869d12be1a644b2819b129e165c4ff842309b6171400c869b12c61a34199832f070e005458d8569117e07b42b181b512a6015c43e83db12ae1d5c35487690f26145c04e87f1048e171a04ec6970a620cd419980cd013e027473c49538d2e066c4a785c5003214c419a833312a515e634b819b129e171400c85310a5a0cd4199839f002a15e44a9c0cf1d661fc22bcc5c5003214b4298839f0af221f600a86970d3a257c34c89650336253c2cb85c5003214c419a8333008a010c72880cd14d621f43f8808912a60d8c08045798b8a0064296853106920e7a0cdc5c5003214c4296852703360d1c72483eb0af20fd20cdc6970d3a257c34d8963033622fc2b482a30b8a006434c89650d1a14c4296852712aa17ac24f84d90c861ed4354875f08ba0ce41f583f5073e15e60248349802a000a0cdc5c500321a6c34c85310a5a0ccc1978ea11d562c940cd8565074e07bc1a3834904fe18320cdcea11d562c942988527163615e475c834703360fd275cc69b0d320cfe2f2860283373a840db83c90b8a00641b885310a5a149c22983471c922bd41f5833f00921cbc398869f0d421bfc35a80030b8a0dc434b8011002e0d940128a6b158e254c045819a9d57171400c86970d36258c34c89650a6214b4293833506660cbc2f585ed12aa24c41a38e4901b60fac1fa80490006004400b80cd1caa01ea750c5c500321a5c34d89630d3a257c34c89650a6214b4293832f0b323aac47f8e8f0fe23a841f583f5074e0e7c024805700f21594421895702b217b44988e251ca9255e34b869b12c612644ab83670005056634c869712ca0b5c26f869d12be10ac12381710d36258c346833502b13abe34c869712ca0b5c26f869d12be10ac12381710d36258c34683350bd6127c0acc6430f6a1edc35486ab0dca1b343b58145017a145c08c8159010a394443e4ea18d2e1a644b28eab0d36258c3468339068e25542f5849f09b23a842b286430f6a1aa43af845c9d43171400c85310a5a0ccc19783a503da3a7600b8563128b08bc0da45c58d2e1a6c4b1869d12be1a644b285310a5a0ccc19785c50aca15a445f894514460e9c0f785990b2e153447f894f030e0d1c498860d0bda289a4a2c6970d3a257c34d89630b8a15a445f8e9d1d4200dc0188035103e1fc40b784a3085625144a78eaf1d671a5c34e895f0d3225942cb8527066a0ca4521805b10863ac67378152928b1a5c34e895f0d36258c2e28569117e00d43f88037103e00c47508e9d0a62149c19a83291d620fd41f8834706923acc4a288ff00b2210c75bc1531d6b014c00149458d2e1a744af869b12c615a445f869906660ca410e8945030e)) (q (ReplayFast.packedGroup 6 0x2ac40ab86970d36271434c89c70e3a26bc2f58b250b86136c2bc826d15ea0dc4402c6d306811c760398ab10d2e1a6c4e28699138e114c38e8af50e2217b42378b248e3b01cc34d8697138a1a644e3871d126e17b423a8b248e3b0cbc1948a328e230d14369c73703051b2e03986970d32271c34e89c10a4e0cd41998329043a243c36588050c0e21640a980510006001c039869d0d2e270434c89c706520ccc10e890f0b32149c19a86cb100a181c42c815300a2000c5218ab1065e288c0578a6b001e079456381bd11c11b2e1998531066a033c06586b1809a36da350c6b10da5055e34d8697138a1a744e086a111c215a40398aaf02ae18340018013158a06f40038a208d4301cc0ab860d06660cbc0f781e705a30024001415780e61a5c34d89c50d32271c34e89c10a4e0cd4199832f0652243c2cc8b1b0ace15a44c888e112ae07bc01a88050c0e2164758804700fd01ce34b869b138a1a644e3869d138201cc470856902ae243c0c885990a8e2c6a139cdad0a71055e0ab827f0d361a5c4e2869d138201cc47085690d32271c13982d10ce22c6a168c69b02ae063434e80731d1509ce0ab818d0d361a5c4e2869d138201cc47085691d162c7a0abc69b0d2e271434e89c100e623842b48699138e24dc0c985ed0a96151c58f407384e6015c0bd86970d36271434c89c70d3a2704346807313221284213856702ae243c0c389370bda0b4415086430f6a1aa472645cb8afa083e29f860482af09042cc82d5041e172c70c871080e709cc02b817b0d2e1a644e3869d138201cc00c8035100a05c4123842b01821b2c354871102ae24dc0c3890f0b320b5410741578d2e01cc01b882d006a201434d89c50d32271c2f686a080e709cc34b869b138a1a644e380730bda17ac49b89af030e036c29883350666020c0408043019901ce139805702f61a6c34b89c50d32271c29883350666055c40280cd008601cc42c808109be0b5c0c3893705421b9e0b68e2880e709cc34b8699138e1a744e080731299055e34b8699138e1a744e08157030e243c2cc827f1649055e34e8697138210ac123817104e6015c0bd869b138a1a644e3868d126e0b4415086a1105a09dc38d871d0d521aac36587250dce02f418b81571cee21620abc0850d361a6434b83350292035c72885c31126055c55046a18d361a5c4e284a305421a644e382d102e205ec13b871b0d523a5a139c17b0d361a5c4e2869d138209cc2b38569132223843508805108605c44a78187126e1a6c34b89c505421a644e382d10d3a27042b488e10ace264413b871b0d521b644af8019006e20b44b1c4a30211257e2b285310a5a0ccc19783a503da158c6d049578a6214b4199832f006238ca4a7c8430d2e1a744e08699138e25364878599164a24c62a58e1290871a5c34d89c50d3a27041398567132215a447086a1100a1a644e385ed0bd624dc4d78187121e181c06d88588d4314c419a8333006a033a139c69b0d2e271434c89c70d3a270413989371262210c0c386a1121e21642cc8b2501b617ac4d74843908618f434b85470d361a644e3869d0afe154c4a6832f06420a5c04e894f0ce22b1c1438b2692ab11b455d494f8ce22b8a4a6c8430d3a151c34d857f126223fc57249318d2e09cc13f89368d431a5c139893710861a644e3869d138214c419a8333030e078c48780cf0c0e201231ec5470d3a1a6c2ab81d10afd09ce42185470d361a5c4e28699138e1a74197832104da17b41398b250c0a2b8c29f85e30afe2c9c0e882f18d422b1a139c69b0d2e1a644e3826d1086151c34e89c1065e0c842c782730c0a14fc2ea85e30afe15f40e88297013a14e41b8826d0d321a6c2e184530ee61a7c397833d04be11d456842738d2e1a744e08699138e163c34d89c505420b442f6826d1086151c0bd868d126209cc38d86a90f6a190c31e84a11322177429c81930aea0bc2498c8430d361a5c4e28699138e17b434e89c10b1e23fc17885390bbe36f459448ff865e0c842ab855315962ca4350c297050e0272178c7750d421cf438087730d3e1cbc34d8697138a1a644e385ed14020b4442185470d3a27042988335066615fc2be81b703c607441b880cf159620140ce819f048e0d041788af706be0e1c58148438d361a5c4e28699138e1a744e08b1b0b32243c421854b031a2c7c45fc5ed126d210e34b8699138e2c6c4218671163d21f656f80d11529210e34c869b0bca397a40fc5391b4a0eca3f8c3410f971cdc0c047b78dca1f2c36c46ad8d5a1e5a3cac00f01991d5e4b9865f13751d262518e948d4f14c419a8333000618340c3803d00d20134065460d86660ca4023821c8c0f04f4101859900b2020c52145878b0e14ec2c245c5943228541bb8a208b87183429e860682b30ccc1978db703d9027634b869d12be02744a684270d36258c2b3869912ca170c47f85990d1a09042e587950d561b6c0ac881f054a05bc25081048b871a5c0ac881f0b8a1a744af869b12c602744a685670d322594298833506660cbc19486a70bda24c43a4894f0b2e2c6c3ab821d01b6011c2e1800300fa006401080cd117e003c72a47578d3a1a6c0c681870b0d170e34b869d12be1a644b285970d36258c04e894d0ace056440f82a50942109c34685c302de3a6c3ca47498d2e1a6c4b18159103e0a940b7809d129a) (ReplayFast.packedGroup 6 0x5ec50181ef038e23da418c2a102da128c082470b8dba1e6438547b782de1eda26cc6990d2e1a744f984df09b221ac06d89d48d571a6c34c846b067d10960018335008620c205cc0b911b9069e2a2857c820f1a7434b855b0b7102e605c800d0a620cd41998007019902e600380b90d3a0ccc197810706ce07b40d281a71ca50d9e34e869b0d2e0ccc19785510afa151c72385b8820f003434e80b9002a14b4298839f12ae15d4000851f06660cbc08384191ca60f8c0d2807f042e0792083c69d01771a5c2db40b98d2e1a744058001017220bc0b7805711ee006c121800706ce041c35586cd018202ec20f8085139e18cc212410780361a5c34d869d13e20a94251816f020d20b60b78eac8d5f05bc3de86af105910a64ea80db1271109634b869d0a620ccc19a80cd101614b428f841f085210944e789a5006210641f1839e8173015c34c86970d3a27cc34d89f10d1a14c419a833311ba039c00380ed01de003444988a5013a18bc4ee80cd10d605ac14e82f3093213d430b880b09be0b5c70f8e35017228a246ec047000522fe34c86970d3a27cc34d89f10bd617b44ea80d912711c863e7872091271a6434b869d13e61a6c4f880d701aa27542f586970d361a744f880ed01de027431789dd0c2e2ca21f6c69d0d2e14c4293833506660ca41f683bd009e014c1dd89e70196054c72889cf101621ac4528089023e293242cc7bd0ede1b7a00fc56b003d214e34e86970aba08e42dc474985ae051a2e2c7490b8a2bac1bd8af2901b1a7434d81b70ad2161c58f45cb8d3a1a5c40685670b95203634e8697101a2692421c333065e38fa413c527066a0ca475b80de8f93114c06f47938f9e1bba33dc0550005136e085883282af00c434e869b0d321a5c34685310a5a17a40ab84db08de170c13f8e850a86209c57a8b1b10862c041ce8377133226944d584d7084619ec30689028cf7090416a867b0f921aa43c985c690873a1429e846f107b123c226482788de1a6434d85c304fe055c41380308f6f04243db81468f531f0c3d44831808a3942413c0730c1b1834001481d821603fa3a4c5c506fe1d22165c52d0a620e7c34e869b0d32150c2c3857d108614fc72f40738d3a1a6434b8073059627ca39bc04900051c7639b834285e32b8c593832f06420bc22e5c56d11ed083e2a5819282af00c434b85310a5a0ccc19784db02ae001c2e5820f074e035438e801703da0d9c2cb8b1b15ea288c56381c306fe237238ec4db000e083c0ab80d50b9600c4199832f0e3a004c0f6479595f20f4458c471d8a6214b41d3869706ce1c742cb8795163620362b488dc81ab1a6c34c80d701aa170a00fc01f1441083e26d8157000e14c4296820f002a0e7a2e5c0150b95181634c86970d3627d434e89f30a6214b41d389ab0ace007451045cb8d321a5c34d89f50d3a27cc298852d073e083c3ca89aa8af31a6c34c869713ea185c4f04157800e055a165c59b1231055e0ab84db0d3a1a6c34c85310a5a0ccc19782cb04fe152c3028193002a004c29f81ed073e15f2165c00100620b2c03e819a85971a5c34e895283371a6434b869d13e614c419a83330652033c10e880f123201742cd8a4282af136c2f480310d3a1a6c34b85310a5a0cd4199832f02ae037c072801304fe001c0f28015001a03bc076839f019a02742bc881d13e226a40cd89d882af136c018815701ba001c16540738d3a1a5c03942cb80261a7434d86990a6214b419a8333002a003407780ed073e033404e82cb0a86172a165c52d0a620e7c2f4869b0d2e0cbc165881d135223ec406801f0b8920762968531073e1a7434b829d103a17143ca88f7003e202a40ec69d0d2e1a344d288dd10a6267c2cb856909323a520abc4db0bd200c413f860101b2001c00981568f2b159c2e28af30e930de457f471d8d3a1a6c2968531073e161c34b89a9106223ec01085c482af1a7434d85310a5a0ccc19781e502ae3a441d34157865e0ccc0f2869d0d361a5c2c383670b2e1c744d4883111f615ac0ab471d865e0ccc0f283670d3a1a6c2c386970d1a1c7446e8853104e0a8c2b487488e3b0cbc19981e50d2e1a342508567155e2b1451081bd107a20741528e9486cf1a7434d85870d2e27c441788f7134a15b40abc021144101ce2cb859d122900c634e869b0d321a5c4e089c700e6055c365871d0b32243c30683670a86136c00180310b0e15fc29f8de10c0a180c01680db00f900c6298852d06660cbc3ca807d041e00c471781e4841f150c34e869b0d3215e42be80db041d210e34e869b0a6214b4199832f03ca0e7c2ab857c89b711d426d482d8dbe04123cac531066a0ccc197802b0f2a07921b3c69d0d2e270434c89c70e3a16640ab856500e61a6c4e2868d065e0ca414089370bda0a845598367036e3a344d7846d15ee1f2c1a2469f852a18ba2c7c01300050d9e34d8697138a1a644e38073065e0ca414089370bda2b940ab88ff0d3a270438e8599121e18342c3857f0a8a163c1b380028b1f1a5c039832f06520a0449b869b138a1a644e385ed0d3a055c2c3837113821c7457288ff0afe151457b83410e5e1a7c3b9853d0b1e18ac4d98b290c2214e21b3c5310a5a0d9c003839e8e3b01cc34d8697138a1a644e3832f06521c7414088bf16491c7638e81b702ae1a7434d85430afe14fc6eb471d80e6))) (q (q (ReplayFast.packedGroup 6 0x1a5c34e85310a5a001c00a83a50aa216da165c6970d3a16f2150c76f0da1057e19a8531066637520abc69b0d2e154c315406b80d6000a06dc2a3054a23f401b883280f314c4293815700f23a1429d853d0a920a8439b83ea80f301e434c86971262036c34d83350a620ccc0068007002a0334407801f0a8639ec16540db8d3a1a6c34c8697066a14c4199832f0a7e14f400a800d000e004c06681e5101e15fc00f407980f2055c298852701b601e416b8eb880f3055c0388079000505062f18543017b154c2a0407982ae057c1f1802d0d2e1a6403b880f0856091c03c886f00ae1a6c4fa830d075200b421581710d321a5c34d89f501ce22ac05e89d1077227b426a811f02821bb439687710e4e03bc4f040bd805a10ac1238171011213e405e86c90f9e1d6c1ff430d9066037406f82a5094618042fd882d0032006c00e860511fa26ac2ba854082bf00b434b869902ae01dc407842b048e01e4437807100ae17a434d89f50d1a1aac2f58119000614442b28543001a057c4e8813f1156039c1f6883282bf1a7434d85310a3e10642a883650af904fe0b8808909f202f436486cf0f9e1e6437786e902be0c3409f45eb8d5217aa355c69b0d3214c4293827f07d611d42e146a98d321a5c35589ed066a147c190856500061aa4455800d02cd1aae293851f099d1aa6016842b048e05c434684d5023e050437586438ede17b63cd85c88bd7000c288c015000e007a26cc0891155007e01686990d2e14c42968333065e07bc1d288fd003e26aa24fc48f01f502d605a803088bb0e241a844298a921aaa1f6c16f054a128c08288590c850c563b786ea85e7178c2a042a18a62149c150854081ab03544338851024620ea06ac0d51116047c4c142d786660ca42a5821c854315241fa42778bca369a076c02d0d361a5c4c6856911990356090811d113d02e65628b21050e2b7a016c0d5000e0ca405c8527066a1a5c34e802d1d6221aa06ac277017203540768a4481ab0a8405c85270d321a6c29880d50b86036e23a83f481ab1a5c34e802d10d602e429380d5054214c406d82d7002a209c1f842d78d3a1a5c05c8527005a21ac06d89d509b21a6c4f880d5105e0a9425182a104ee1a34298852d07ea0ce42a4845d06a61d7c1d286a90aca1ed432140ed8d2e1a742988333066a02e4067880b04ee03b2150c0b9066a1a5c34e815704ee29142988333019e202c076ca27015e03b453942778d2e1a74016886b0d3227cc34d89f10bd617b421440ed8a4e02e419483350d2e1a74016886b1cfa054a05ac073148502ce54883d7145d02c60448a6a805b02c435486e501661a5c34e80b906520ccc016821d122a149c29880b507e20cd4076415980aa37aa076c05900aa202c6f580ce816b00b405c869d0d2e0ccc1948031043a2454039805f148500b607680b10d521d7c34c86970d3a27cc26f80b90d3627c42988527005a0fd419c834713aa17ac715402d8d2e1a7434c89f3016a03b405886a900621b9426f816d017214c419a83330e92016c40580cb005a39b2076c0b10d521d7c34c86970d3a27cc26f80b90d3627c42988527134a128407689d50bd6051c1fa8031067611720a3c54d06a503b605a817b01621aa438d86e50d321a5c34e89f305ae137c0b680b90d3627c4298833506661d240a3893901da202c065800504ee073c0f1804d02b109de06c803e82c3013c00140ed8d3a1a5c056805901da24520a3c5ed054209da076c18701b2010205ac69d0d2e02c435480b513aa1b9434b869d0a620ccc19a80b9019e202c34c89f309be05b4293874900b61b2c23683f4816b1a5c34e853106660cd405c80cf10161d7c372869913e6137c0b6869b13e2149c2f5849f0e92117402d8339016902ce34b869d0d3227cc16b84df016502d61fa86ca816705b40a340b18d2e1a740b6869b13e21b64058882f09460a9408240b181721a5c34e8531066a0ccc058880b0216033a058c6970d361a744f882f313ba12643b486f10d3227cc26f816d01721a34058830f053a0274074810b114a13d428b8161016e02cc50140b18f6a1a5c34e80b112721a6c4f882f313ba126405a87250d3227cc16b816d0d1a0c5c45f863f0c2e027407480ed114a000c17b82ef125607dc4c4423f8262000a05ac69d0d2e0c54121823f11ee245434b869b0d3a27c434688bf021602d432142f38d2e1a7405889390f6a1c9434c89f305ae05b405c869b13e21a342988335066603ac07888a5013a0a741798317117e042c06c80cf13aa202c24f8243047e190c47b8915016b159442140b18e4a1bc436c86990d2e1a744f982d702da02e434d89f10d1a14c419a8333054220c441783ed0a2212644ee80eb01e2229404e82f3062e058404280cb101602c405a46e781de000a058c69d0d2e0c44058816101d6229205ac6970d3a1a6c4f883ed0942269424c89dd0a221b64418882f05421c94378869913e60b5c0b680b90d1a03ac07888a5013a0bcc18b8161048602d447b803714050fb634b869b0d3a27c4150869913e617b434687b50c861b64418882f0dce159434b869b0d3a27c4136813d017214c419a8333065e042c067880b00b61b2c44985cb03da004c072800308da0fb2449c5310a5a0e9c1a380e48dcf159434b869b0d3a27c4150869913e617b416b84df01720ccc19786e70216) (ReplayFast.packedGroup 6 0x20cc25182a5003e01a4035838f005a14c41998335019a203c215824702e2159434681050c861b7a035c0690d321a5c34d89f5005a01bc2b488fd00fe0074199832f03de007c1c486970d3200d4407824500ea006434d806b13e901be00e8079163e2abc34c8697065e0ca41408adf006709bc49d401d80d20074081806f003e01e434c86970d3627d434e837101b601c42aa8547070e15fc0db803314e6296c01386b90e461ce41a083430bde24ec0c3848f016201cc17840338d3a01c42a3869b003e15542bf838706e20074081807f0d321a5c001806f0a620ccc19a8033019a203c0bd80af008e06dc03c86990d2e1a6c4fa832f064228ec52280270d721c8c39c834106860f242f780b5146224ea038c0db003a01fc34c8697000601bc2988333066a00cc066880f0d3627d4016852d065e0e9c0f6854d11fa064c0c8856901b229941aa80af00e2290206dc01d00fe1a6434b800300de00b42988333066a00cc066880f085605c400f80790d3627d4346852d0a3e0c8431e83a701b60d8c4f084990212059c092812f01d204c4437898f0c5e27b416680bf015e395a084c54d0c7a007403f86990d2e000c037853106660cd401980cd101e01e434d89f5005a22ac0808295017e02bc043892f034623f40c981910ad20364520807106a9036e31e801f0ac6007434b86990a620ccc19a8033019a203c03f80790d3627d44e8836f01d6124c4558089017f29cc532863914e9007603f86990d2e000c037853106660cd401980cd101e007c28f83211066007400d89ab11fa02fc08483630596068c06d80f882130cd428f832101f6036e0288166817f1a5c34c853106660cd401980cd101e05c434d89f509460a9408286df0ede1e6c037801b11fa00b421582470d1a0cbc0f685650b9101be019801f00de18f4037848f0d321a5c1978321016228a42bc829712c902c62f3815680df01e451386990d2e1a6c4fa802d06660cbc51085690c7223f451481ed09261a7a019c17b0d321a5c34d89f5005a00640348245016200d401988fd106615a4151806f02de128c3858108816301a400f838900ea091400c807f0d321a5c34d89f5005a203c058856911fa01ae01b8833054a128c41680570d321a5c298852700d60fd4437805b138d02c634b8699101e05c40348075048a00640bd869b13ea00b434685c90f2e1e743cc872d0dba1c3c03788fd006e0b5c419406f85460722034c01f00fe01a42ad836c80d3123c00f405d8bce36fa00fc6970d3214c4199833500ba03344078069003e01bc2ab8da080df01bc34b86990a620ccc19a805d019a203c00f85450d3a1a6c19781e51d1501a634b853100ba01fc34e852d0a3e01a41d285510b6e19ec20c406980d21a5c34c853106660cd402e80cd101e1a6c4fa802d1356159c0588a65144202bc52040b180de153434e869b1be901be03486970d3214c402e869d0d3614b41cf806f135617142a38df480df14c434c86970a4e0fd40cd89c680d301fc34c869700d21094455406980fe1cdc34c869700d221bc02b802d0a620ccc19a805d019a203c21582470a4e147c20c89d1027e046408f84cf13d901a603f86990d2e01bc4558069000501be03f842480d31a5c34c853106660cd402e80cd101e00b428f804900da01bc20c8919138e27442cd80b080bb1a6434b869b13ea00b400c805d0ace15a44d588fd048a00dc01a8833101e05bc15284a3085601a4756406b866a149c1948eb080d3015c01686970d321a6c4fa805d0ace26ac2b488fd006a203c21580371066128c152816f0a6214b42b2839d048a006403f83350a4e147c19481090db61ee436680bf00d2000c06f882702a6106409284d913a101a602b86990d2e0cd42938329068e271c02d8eb110dd017634c86970d3627d40d280db034a0914186839900ea1a5c34c8069101e05c400c806b0ede1b4406082d30f3a1cb438786df0d3627d402e88fd006e258c41942d3805a1a342e4405d80ae1a6434b85310a4e0ccc19481c902f60fd410e89c700ba2462035c1a500ea0914016868d0bd901a60d2801900fe1a6434b869b13ea0cd42988333019600d401988fd10660a8c34b869900d6271c34d89f50946015c001806700d221bc48c84dd05a501d600c86990d2e1a6c4fa802d066a14c419985150a2610ac211880f138e032c01a803300ee01d402b88fd1066246443782a305a70b4c3db430d834a091401686990d2e1a3419a85310a5a147c199839d061a1724215841d0846203c4e889c701960f8c20c430d80321a6434b87970f32136c36e89fd0d321a5c34d89f505af0a944b14245805a1a6434b8245048e23f401a880e834b1a6434b84db00fe040c01d80030a620ccc19a80470195057e528807f0d321a5c001860d123229ac1048047145501fe0038015005a1a6434b869b13ea01fc4d585670a62147c0af8a6515fe0694587841907fa27420afc07f02bd069634b86990a620ccc19a80cd101e00b434d89f500fe26ac2b38a651442007c2e280af0a9a0d441f18a4082bf1a7434d83670b0d01fe34e86990d2e14c4296851f02be203c16b83f706ca106400383a50aa2394c10f815f0d3a1a6c298852d06660cbc1d2839f0a8a15fc0d281e5061a01fc1f68df9141602bc51a43ed943202bc51e407f8002085c1f1807e861b297c6fc8a5485af)) (q (ReplayFast.packedGroup 6 0x1de41648e5103fe1a7c46384dd0ad6172c464460d8c72187a302c5891b61137644780890ff9107634e84dd083a15b42b48992883b1a7434d89cd0ad626520ccc70f083904fe2ad8199027e15442ac86f31641066609f81990ab22b320ccc13f00be080473580bf0aa2021434e86970a62147c19783210ab216f45908b07052e0fdc20c82d70c0a133423b83610a261cf435485750f8606643ba86cd0c1917b60e1819e827f1bc42f6813f0c1e0cbc1908296827f123c09f45ed8aa21d0c378860f065e0c8414b813f08ee15442f64779899a0f1a2f6c69d0d2e144c2de85ed07ee2bfc05c84248de31544378476f8c2625423afc5310a4e1d6e10b83f48de3156c02f8201017e021434e86970a62147c2de83f708321bc43a1c05f0a6202fc042851f0d3a1a5c30785bd083208041948321059213341e28ac5157e0cbc14b81fd0c0a144c35485750c2a1d0c3a4c0f300051d0e29f844f017e0214463869b010e0ddc4aa460586520c8430282c88de3183c190832f052e017c29f8e6b099a181422783c508ee114c1e485130d521bc457f83610e761f04397846d068a2bca378c69d0d361a642ba81990c2a23e447986570de11c9e1b0861f0e821c963c787ac8e371e3c3e3470f8c3215d2385c00b00051bce28985ed8d3617b226ec69d0d3613722bcc69b0af22302355c19d0b1237a2306c69b0d5517b62f6860d116e159c45946ab8d561bc6476856711a91bae02f8333065e37ac0f6441d8d36107437546ef8ce20072376c3d11bb5172e32c88f8883b1a6c2e589db0839021e4478923010e1ff205fc55d017d1bae2e5899d0ad2234a374c1850dcb14e473886f2817f156c05f46df8d361a5c01689eb0ad223c2169c2d305961a6404e82d30cb2256a36dc69d0d3200b44f2865912f91b666fb81a08daf368c39846d19ce60d12367c4c11ba51b3633185388d97163426083b68d9319bc351c6a30f891aae34e869b1342278c2b688ea8c0f37cc56c45ed8d3a1a6c30345798ad225a226cc00d0bd902fe26c855914b2178452a832f06420a5c53a82870d56154434e86970a62147c05f841914c216f42c6821f07b502fe5328a5f00be14fc298852d0c0a133423b83c5089e02fc0cf81b71d0215d205fc7070e461ec438287650e86299453a835f0c3e0ddc2bc80be8d5729640688a4c8b971a742e546a989b6126a34fc4db0d3a1a6c1868659118226142b68966861b1a7434d86990619190e70783608b97239c4ed899a89b71a6c34b802d0b96136c2b589a88c1b15a42b589228c0f24a445a856d1241181629f85fb899a11422f6c163020117ae3bc85388aeb1a7434d857512ba251c2b489488b9329f40688ab88af310a452d45758d3a1a6c45d88bd0ace22e228ac55b0aa2144e02f85310a5a37ac1d245119bd2067a26cc00d09b1137647188e50ace234226dc69b0d2e172c47d44d980be000a09fc69b0d2e04fc26c86150c26246a26cc6970d3604fc04e8617124d02ae00681630155126e1978321052e02e404e44259c02068220ec56711d10ffe594842915f10f6e6f481a087471df429c43a18eea14e21b3c47706c10d9634e869b0d3216742cd830d93de23d42b689a285e32b1c593828715c50b5e2ee85e115cd0b4e34c809d127e195c4a142cb8cca197c00e424583420a1c56e423d87a22a12059c3a9098202ca0fbc377068102ce0598a9c834f1fbc3ff808d0fc1017e19a804d00a2011c19985310196015429d869d0d2e149c28f84cf0aa215742ac855b083216f410f81f303ee0fc40d3824500be2b0c58c8b110b12177429c87750f861c040ce81b70322373202fc52706520cd40a9823d059613043f5880100be1f6a122c04d00a20154023869d0d2e14c428f855b083216f40f981a70a4e0fc40fb821f0ab2157426783351ca209140db82d315862c645888589033a17746f442d38a4e0ca419a815305a608f65218a2f149208f451e42d385961304169891110b6017c4d642cb95122a741fe83d7006226b4332896c848b01340288055008e1a7434b85310a3e156c20c85bd03e614ec34c81a70a4e0fc40fb85590aba154426783351ca20ca40a983330196064412282cb15222b0c5888aad01aa373410488b10cb222b2165c52706520cd40a982d7059509161228a3c85af1a7434c84c105a627244e5885b0c0e2442169c3fd01122c041eb8890859728bc5448a9d14f20ff41eb8209120909165218a2f147e292411ec4c10bba37c20d3c5310a4e0fc428f84cf0d3a1a645158a61149a29ac26083d7034b26e44da8599120d068e29c819b9b5a0d720afc8750ff5055e12980ca827f24744968924825f0e8429583a2821310b472040eb886a138c29a40e98d2a172206dc43d0195036611e85c6816b1e4c36b40b18a3214741f8407f894e1414217853480f30cec21083da80eb0034051407389360412037c5e508de113a00ec01d009a01ba038cdff033d01be001800d003901ae116820080bb1a7434d8555070e069a00fc55f00b9007600f801d02bd01a63e58342803f007c03f86990d2e1a6c19a85310a3e0ccc190806900d60e3c066880f00de01c40b380eb01d225943178579145202bc7338a4880e3007400f806900d60e3c1c383350d2e1a642988333019a203c03f8527115602244e8840d07d6271c46e819a80df1a6434b869b13ea) (ReplayFast.packedGroup 6 0x1dbe1bc835e8ed710c43b547298e520daa3b5c2591c89161634285848ed3071c0c04767847206c23b2c37106811d8e10f87618b8216ea3afc3d10e87370c1d9473d8e661b542d2472f8c721cb61d087a90c3d1cae2e085b68e530fdc1d9472387660dc41e483508e3301140a4813a8e1f0f5c1d94707802a399a380c26d03091a561fe83608c830524072416f80a61de206cc69501b101ce0b7807280f3135c03c416d8d2619020a2c16d0289050e0b681428c7f1a4c31f40c182e20302082c16f0209171e34a85c681a71cb406946f38e461c6235fc7230d7d1ae639186b88d7b1d9435e46b78eca1ada378c7b90ec51bbe3dc87608dd71e3c3d146d58f561e22366c7c30f011ad63e186b48d8f1f043cf46c58f821dfa29cc77b0a71145e3b885168d871dac28b46ab8ed2145a18bc7670a2d05ae394831681a71b5406940bb8d3a017c05d415b82d6056a0aec16b02b9042627f810882af05e40ab40db82f2036a354c0151cc91a7e02f8dbe8d1705d472d468982e63962067c179019d03260bc80c8818f05e406340cd82f20332065c1790195054e0ba81528ca31a6c328464f8d36193a326c69b0c99192e34d864a8c931a6c324416782e6059a341c6970d151a0634c86828cff1a64340467d8d3219fa331c6990cf9041e08380928c0f0b9c718460580aa0f1a2fdc55d1b41172e003881c8b930c5c28b8e390e55171618b872d0e5500462ad841700220dba2c2c5c10b7115e60df819e8157012c055457587a20d02296c5e50a81144e1ae849b9b561bd220ec7730a7101ae026806a87db12e46e9433d88ee36ba19acea306bd0b5e6e483b685a7004c080419b9d4a0d720cccea3068102fe338859e8127024c04ec05f1b79024e298869700be1a742db851f0b7208d420c805507ee36840498abf159a066405f805f0d3a1a6c2be809d06e2066a0ccc05f0d2e1a742dc82351b42024c55f8acd066a14c42db851f083201541fb8ac5099a0f141e4819906ba0dec6f58a0a83331cec39e87c10f861cbc3ba809d158a14f40cc844f1576114c09fc3770679027602f85410bca2b1c3028aca81270cd4298869700be1a742db851f0b7208d420c8055043e0fdc6d0832f06420a5c04e82d714be2c1c56c85dd050e068438287010eca1f0c3628713099a0b4c15c826b012602440aa806f027e04dc581814904de0fb40f18aaa85af017c6fc80bf8a8e107204ec5310d2e017c34e85b70a3e16e411a8419066a3684190832f052e087c34d80bf160e2bfc56c8287013a068438387230efa13340378b030c7236c43318958817f14c434b805f0d3a16dc28f85b9046a106419a80bf0a7a0b5c23b85fa817f126c298869700be1a742db851f0b7208d420c8055066a13341e281f106423684197829707ee14b419982d301720b5c23b844b08da000c1ce875f000e079c2e280bf0a260d7224dc5310d2e017c34e85b70a3e16e411a8419066a13342a085e50d3a017c2a085d50d2e16e410f8da105ae126c5908ab50d562c9a24dc321065e0a5c34d86990936027430989590cae258224dc2f1050e18643778ae4866b017c6d085c9066a017c34b869d0b72087c2db83f70c0e37e429e805f1b420cd429886970d3a16dc28f85b9046a10642a085470a8a056424d433580be36f419a417f84de05fa28ac05f0d361a5c316862b050611dc21243358d2e017c34e85b707ee36841978321052e0cd45668ac50a2a29f455c869b0d321a5c194832105920b0c2f28acb0c7226344a0898b0c32195c4bd844912fd145602f854114fa2ae45628abf0d361a5c298852d06520c84164819905860e7455d8377127a25ac30a8968866b181c6fd857500be368434b869d0b7221f429885b70a3e08d420c80551cd607fc190832f052e0cd4728852d0a4e0ccc19482d708ee16140a982170af2079c28a45859cd61a6c34c8585013a184c4a0865912c11616735869b0d2e0a1c30c8617150221b44c6811d115115e629e83e31bda111c1e245758aea37ea289cae70bc2017c6d0873d0f86144a2bac05f0a621a5c34e85b70a3e16e411a84190a82368443e80551cd607fc190832f052e14b416b84770aea15340c485148aeb14c42968333065e079c7038515873a02fa16bc05f0d2e1a742dc821f0b6e0fdc6d0842506c21cf43e182d70a271dd429c858905e1137639186c689b71b0c0d0449b80be1a7434d85310a5a0ccc19781e5073e161220ec333065e04fc6f581e483331774562869d0d361a64199832f0a92153456581e7158e18e4338858913de23e429c856b033504fe02f869d0d3614c429685850afe15146f5839e817f066426d405f8aba1544375855d017e017c1948321027e16cc2a8855b09362afc5628ab90a2a10741fe8ac30ef20b2453e869f058623042b58578893702fc190813f0ab615642a885b3043e017c346832f09362c84583829715ce144c354841d09ba15d41fe81f1050a2c6434f86890ef21f3455187cf05861e444608d9f0af1137626d853b0d322ad4593819d0b121c1c391877d0a72176432983ff06ee236a24dc0bf064204fc2ad85590aa216cc10f805f0d360cbc14b84dd15fe126c05c85cb07fa2c3c3bc887c8b971dbc21244dd817e0214190813f0ab20cbc14b855b0aa216cc02f869b0d320cd419485150d5210742ba8615050e2b641fe8add0786)))) (q (q (q (ReplayFast.packedGroup 6 0x51411ec56d0dc5049e04e830d0ce201e4016865706e21a7434d83c9024e278c1a8805f0a821a7434d84470bca1a9c4e94127861a01e401686570a4e147c1948321024e046426782c90db5049e1b8807907920c3404e83510b1200b409384f7047a00b44918aec847b02742b2837107920d4411e837f07a20f6448e8a3f143a01143854127813a0dc41e4830d06a208f42cc84a1084219dc34686ab024e387418b459993f20f444fd423d847a2a4218bc37100f20274016830d0cae19dc33c83170ce2159402f869b0d3216641bf83d1123a2c4c50e85e50c06002c221836c8b3300b402f869d0d361a6434b8aed15ee0f5c2f28603028a110c315885f0c261e5218bc3c90d3a21841a8814507b20f5c5764127813a0c3433b84a10d1a108418b87930eb219c403c8599061a01e401686570d3a1b7c093812d11320be40ae46df87920274186867100f200b432b865906e21a7434d86990db60d443ca861312f21124221860312ee1a9e19d8af68b331ef43e8802d0c1e18fc1878e208adb1e4c0ae430d8d321a6c34e807913de0dc404e858900be0c342a085d50bca10743c3859f07920d443ca863916260f4457b4429800a3982186c05f0481027603c837116221634214830d036e0272214cb110b1a01e401686590cae10a42b6809c8853024c34e869b0a4e147c197832113c626142678133003e17ec00a848f052e040203cc56b0b3201e402f837d0b2e109c2ea8540884f16341ffc77f01750df62c6809c8533177400f8b26813b017c08385fb043e150456385d51bcd01e62cc85670ad60dc434d86990a62149c4a686a700f2166c4e183eb06a6114c29885270d321a6c4e183eb06721634214809d07fe107436385f3020e17ec10f8de7159501e602f8079164e09062f3854080f30dc42b38599129a1b7c02b86a704821a6c34c869713ea163421385310a4e177434385eb0b8e1bac3cd807913860fac1a9842908a617cc5924079853227fc34680790be62c942148af506fa0f3c3ac46df8d361a64298852707e2290c4a989c28d4f1a6c34c8565122e1b7c4a889c30d4e290c4a9c35107a62bd24a8c6990d36245c29885270d4e0fc236fc69b0d3216342b2805f0d2e14c429386df138616941f586d506720d4c3bb85d50cb60ffc4f484430c551b7e1e483d107ae0d4434c869b122e28ec353c333065e085c46545c38d8e10722ccc5670ad60dc42b2805f0d361a6429885271622162436f891d15da0fac1bf8a1d00160db42cc89c30b360cec1ec891713ae28fc22189e90cb60e8c6f78181042e2ab22cccb110d361a642cc86710b2e242c58980310cae26dc22186a70b851b7e4a886df162216242b383710bd61bac1a984530be611d458946df8bb21b7a4a8cb110ce21b7a4a7c1bf033925361b8869b0d320c342b5856711f1244e0e7819091df175c29c48cb8bf6079a462c1bf0302382c0ce47859c061e12460c1b711811b7e2148b1281db231407642cb8c6602ea076c0ed05961b7a458c69d0d3222c42b48912918b1a7434d8699118a0b2c32b8987131615a446548c58d321b6c4a6856911de1964462494d8d361a644f4865912fd0ffe2ec83fe9293163440f43ff8bba0ffa4a3c3770345186e31c861a92873a241a0494180be1a7434b840d0b6d24fe707835c8c1b175c306483d88a620f249ec00b06d924ee73983429273187439285ea926f124c1b7492f9d060602496c3a10d9a15ca07ac0f5015124ae70283b292531ae43a24927801e36d2492c1cf1231248e32986571ba524861e4881e923b2c3c57d837715d919863a886530eed196e32d86610039246e1bb87f0923300240d8419986ee066248acea306b906660cc835c922300c432b83b4921f000406580c904ae00fa482c15305c6038a481c4eb05ba054a47fc4e1099d23f602a82010786028447a48fb82ce23de006816091eb0c240b348f3895a12941b448f18c6e187a476c6bf0ea923ae143819e91d311dc473c453089923960688c1c91c734440688c8a90670f44419482f87a220ba470c2e104920cda46dc55b06d5235631c857291a718e42fa48cd886e3912464c3d707a22faa463c3d707a22f8a460c26d032522fe3bb85390ea2383c39148938aae224a45ecc1d06f22cea45dcc4d06f22d0245bc10b01c522d6141819e91670ff41d948ad86f22d6a454c6fd06812296218836a912707440d8488f86fe15d243ec29701f1188623b862090df14ec1b5486d873238b2435c0d119bd1f1624787c490cf0aac3264859880e0e2c1b5472387fa1c8c1ae485187a2210e3bb85390ea21bf4419c3b5097220ca41dc46d1c5920ce227883188a60d12417c3b3105b0fdc354482788d2113a394c3710e512076236835490171e1c20e47ff88d6182a3fec46b0899075e2ab81d68fdf14e41fe864283af075c14581b28fd7383c1af47e1836e1f3e00981b08f8b005c3e247cd837a06023e5c42d06a11f162aa87c48f8f12e41db47c5870e0db23e1c27306bd1f0622983548f730f4440f47b79ce615d23d8c4a90c991eb613781848f5715142a047a386ee0d7a3cfc10b007d1e661bd835e8f2f06dc0d9479186fe2d5a3c7c6390bed1e261fe8dcb07651e060b180748eff0fdc40f477d8a9a06523bdc43901991de613d81948457157411581cb03611dd61f483548ee70f5c3b8c0af00c5) (ReplayFast.packedGroup 6 0x155c2c140a3801e028a329c363083118f60bc81770012073c01c462782f205cc051c22d01450ffe2af83fe8c3305d40bb80de8c2b0ddc2b8835d1c1e1e0a2fdc22f0aba080400081b48ad3001c73345358a0a0bc2298c5b90b7e1dac0d845279b4636ac1af8617033d147e31388668a2b12a432745078922179c22644fb8a0e0c1c314868289b7070c2b98785033d117625384b301fd109e0a780dc87ff005449b437d8a121a221b2c04703fa0bf40ff433789c613a42274333810201f412980cc865f01241f283c2803b007447040eb803a03aa03fc01d00fd0ca600e891e8643007472142f1803a14d2165c01d066d0a661e481e587ee0f0a096c5c30be9041e15c8200817716842cf8203079213ea059c0bb1139024e08f884e80bf1bf43d2405d84da17e2018c5f91d0e1e9a016c6d30685007633c801c803f20b440f401d812600b4018869d00be1a6c2be857f071e0ccc197801d0bf6079200ec0b3005a18f4083801f003a00b409685dd00621a7402f869b0afa0dc4346401d8bba1a6c34e805f006200b42bf81b70afa024c02e812d0b1a1a6434b8af7157619c400e83a11bce368c10f819f0b7a186430a82ca803f00b4049805d0532007c57c4299825a00b42b2809300ba00c434e805f0d3615f42bf81b706e214c429383eb01660a64049802d00621a7402f869b0afa0e3c00f8a2885330f442c685750e621ccc35a8751004e0094488869d0d361a644df89c3054a128c215824702da03a435687ba820f00c474240b3805a00c434e805f0d3615fc0db837d025900b6096858d0126007c01682990bf6041c563821f07420bc46d4402d8126007c018805f005a02cc2968b28816700b4096858d0bba00c402f85fb020e087c2a085e5159602cc57240b983860672016c6710bb202e4096858d006200b4049801f025a017c34e8697065e0c842fd8107043e16dc1fb829706522b3440f8de707921e540e1845d14510ca600e869b0d3218e44b089a70c320b2e1b189de8173024c00f812d0b1a2c842ee85fb020e2b1410f83a1017236a20aac47708a104b62fd809302aa105c09642458bba14e20aacadd01262b0c530805f0d3a1a5c1978321002a007c354848f16320a5c1fb8101050e16e40aa821f09b503b624982968177260408e8864806300c405d853d01da2c6434f80bb006203b458c869d0d2e017c2dc821f0b6e0fdc29e85310a3e106457d88530a2a2b0a076c5fb017600c434b805f0d3a177458885890b72087c56183a31c060912059c28707b500c6049801511ba0b2c05980310a9603b454e8b25034b163426085d91bb103b605985270a3e02ec16584cf0a620fc42c580ed034a02cc34b805f0d3a16dc1fb865b103d03b601885470a961534293851f01760b2c267853107e21a7434b805f0b7206240f880ed101500c605985270a3e02ec16584cf065214c41f88333043a0d940d283290666087401886990982195c53c890d041228ba0d2c69d0d3206921b2c3290666087405985270a3e02ec16584cf02a614c41f8869d0d2e017c2dc8a43153a1304483885500b208d4065880081670b2c34b805f0d3a16dc1fb80b30fa216341db854d0a8a15241ff83d715622c6c59285d906c90ffe52285d90d490b2e42f83ff0fa215241658b2507ae2912165c7d10a8a16342ec82cb15622c6c1b2c69d0d2e017c2dc821f0bf62b1c0df8de685971f442a283290666087434d8699065e19c41eb8a410596245c46588b085970ccc19780930bf6014416581e706c90ffe1ff85d9084d0ffe05d85310a4e0fc401883290666217c10e869d0d2e017c2db83f70d320ffc2c6856916362abc520820907661984486456986520ccc10e80bb0a62149c1f8869700be1a742db83f70d3615142a18b2515662bdc522820907662424485874d1bba37040c0834106e220321ffc85f017614c429383f107fe1594199832f119615a21ffc58d017614c429383f10062194c1ff485f817614c429383f10d3a1a5c02f85b707ee15342a585470fa200c442f8869164a2c7c2c585690ca6207a434c86910be02ec298852707e215343e885690062194c21348a18b16207a434c54d0fa2151c34b805f0d3a16dc1fb8b1b0b16176440f485f8bf6217a3e8c333065e0ca419087d107ae28e41e887d090bf39f42a38333065e07b405d85310d3a1a5c02f85b70a3e1064028870a90171a6458d8b1f15e62a5433883d1098226e23e8caf507a6290a3bfc6e503051c061e9881e8dc738dc36146df802e06ca36dc6fd068515a634e869b0d3226fc46f856913851a9e022814901011a361e883410dfa162c29c46799282024a2ccc80b0b4915b62b5818089f701540ff83c5057212e433644a184061c0223ac1bd00e1108602984cd07890efe02a81fe861b015410040bb861a02ea19fc04907c60f0a186c30d091e024a186c53d08a20efc1868002862f11bc226430d802a024a17cc3fd125504b602f86a8824f005c1b6409d842e064203cc009039e00fa016c3710d361a6403c802d013a162418686590cae194c33b86790ce2049c09682f9062e376419f8b12862f1a74298852707d610746e089b5005a017c34d869708a6111c221862b1362184c1a28af885f30d4c23a8dd9162504b6016869d0d3614c4293851f13c626144de84cf025a04cc1f8811910d2228402b82f909f6)) (q (ReplayFast.packedGroup 6 0x5cc0ba813901262a642c48529064e1a0408e811b13ee227444484d50cca0b3433388ab0166016c15f8a7e80b705cc0bc87e7048e05a40b58315028a016402d8598816705dc0b9881905360a9443d80b3114d029e10f817902e60fdc053411d812605cc0ba813902f20c9c29486810242048c44e88890fce199445585ab0b520474053887882470cc429981730a520c9c340809302ea04e40908e451532148418f8671153e08ec44186570246222a11dc52102e60c7c32f8659113e048e0a086828243221444c865f114504760b985a901d2225a053c0a70239046e0ba8173064e14a408d8681107104760458a4a823705cc0ba88370cbe20d2074c3270a521a02059c521063e189434140938a4205cc18f817701661a0c04986250c4603f206ac6c30de211f2049c0b30a520c9c340817302ea035404981230242197c41c40938a420c7c341860f02f205d415e80e9012608ec08f87d50856107c42585a9108d024e08e84a3054a14a4193868101261a4425f84bd02f205a40ba85330662046c3ac85650f7a391431f86750b920a2408f87d5048e212a144c17902e61f74123888481d314a4193868101260474290831f0d06183c14480e8857b05cc0ba8887023e2132049c17302ea024a144c17902ea08ec08f82f70faa210421585ab109508ee0bc81730fba10ac20f88850b52220208ec17302ea05dc408811f102903a6188830f062612fc25e817302d205d429983310946046c3ac85650f7a1e6c722863f0ce2171c442811f10950356290831f01661a0c3078529064e1a040bc8533066205dc06a8e45051204743fa8981104625fc4be82a50946091c21580e90dc2041208ec17902e605a415e82c10dc6047444d889d0fca08ec44c428982f205a40ba81771092219443187db1026218415e82c104771a4415284a3048e10ac2e280e98f7e1e7431f86710b8d0356290831f01661a0c3078529064e1a040b981750aca035416182bd0582137c0748863023a226a074c6e30c1e05e40b481750d260a94251816d0f661eec3df87210d5a1714339811b01d2047427c84f50fb6216c42e8289047616d4314883e81d305e40b987e501d208ec44c85ab10ed19ce0bc81730ce604743f280e9083e22642d488948ce705e40ba87db01d2107c43085a910b5137e29483270d0205cc0ba84df10ca19cc33b81411645137e08e84df11391b8e0b9817502ee205c08e881282371a4c15284a30dc605b206ac17902e605a40ba817711061fd44c08849104625fc34884df054a128c0b687bb0f7a1ab4074897d0b5225d427c841f0eb102ce0b9817501aa14a41938681016626940b9888302ea046c42440b382e605d43328659016526960b981750cae024e0498888934705e40ba832706620874023807c93432a3451683d71531267e00981b2933b177c2ed8d0e9337092410e492b932224aa4ccc10b000e1144413848b12bd26561bb87c28bff0ac42ff8650819f094c0674993846a080246dce690d12236a4c8c36d085e0dba4c7c5930bf126361e2842d078d262e27183f0927b1b3437a481d8a9a20721c4c389127908c622980e4844f08c411382ca9313080c4c3c2b903fd26161a083ad06b9260e22f8e2c92f7179c263848d05e223cc226497988c6120c225497784120602076c32d02e60c7c0bb801501f203b407d49738aba08bc2dd496d86e206dc2c1496b899a2a1a3f8c1bd0fe1127e0b98177093d25a62ac8240847b19c42ec8598828708f40a1496782e605d40018137000e281a4b2c2030309258e1bf8377142d229615682a7036502a61bf8639068622942b940a7814e00040544961871e002c1b54157807200fc21e815692bf00fc01c84a7087a0bc2074c247085603a24aec2ff02ce122c281845092b712b4252836c914b1bf43c145d38ba622947224767801e15743b3495988220f0a4abc4a90c91255600982910369254e2ab81b292a3073c00485470aae224c0c98913129b06cc18182a7003925062a68192926f011c10b81fe92570e9c1b6492389ca1a0248fc1fd0002247c0d845318aba14c248fc53b03212476340860a8b5b084410a855703a2151c0f881af05f6064c15382ca813b085c04e4431886216b40fe82111c8902760fe81ff06ca027248cc5010d05245e18583010619244618182fb06190b7e16f81fe9217142c183868292130c04341424f8b6e16fc1278e448d1313f434448e187a60d02433c50911e9027610b809d101a219c0ca48df8ce217e2465c21f03f921a600081ff03fa06440ca885f05b221a2433c2d910cd22c61df81fd10d30bf4433c24b0595217e0ca82ad0321214e0ef8192909f0dfc1a0480d842e02741568194901702bc01246d3839e1b4a3e8c00f0aba08e40da47959a960de46a0478589d20bc23b5c27b084d1b4e0c882e103251a9600b836e8a4b01541e143f39226073c29d81b287df0fcc29283ee8c5b18b431a84a90ca119e61bc8340845b0acc07c406b809a08b4007855d0cf201aa34fc20105b607f234ec22504b209540d8800103f91a6e0ec89188d3315742df469789860bc2344c4a701d519e60d881fd05f60aa433045fb840219840fe450f845e157428785fb05fe1a240fe8013036a06c414586608bf708bc2ae850f0bf6080418286788a1f143428785be8cf301440b3466184a20b6c165465b83a2) (ReplayFast.packedGroup 6 0xb0430785eb074614e436886eb1bde1bf41e8834306ea315413785f90bee06140c182d5054605b40dc87b505da0832314cc6918a2189e13785918c4a00c601883450e721cd46f786eb131e0612018c5950b2200c2312c5eb07461b443758def0bf216740c2462384de31422ffcc47188616ac6d987350dd617fa30cc28304d517fe33885f90bc709bc61e45c78a7a30cc61b858b10a117161e88453089e12e46ed45b59866137c61b45b398a2315426fc58b07a21b4225fc37712750b062c6858918d10a1614282c0865f034460f42c1865e137c19c82c10a9d0cbe6338a6f097d0b062e285b50b660124137832f058117162d784bf0b1229a22d7c58918c90cbe024853d08a616a42e2860507860cbc1ef84c70b5d1716201844d089e039424083208583149c20683c305820f241a287110e6a06f437588df1691149e63286710a4d16d652b84bf189d16ce52984bf188116c60df83770059165e0688c18850b165c2d582848b5f0bc4240844c8b5305dc0ba80e08b2714f422742858b62012419c854f0b5e0a1463885890da20f2421080d1184d0a1613785a907860f241a286d10e221cc439c8735037206ec6d18def0dd606142fc82030d22164c16a81fd14ce083410f82ed03420a1471e45a984de14f429d83f70806103c2d485b30b6a08040fe82b90406061437a86f91b561c54375836104d617dc23b82830c6e18c22d9c53d0a7616cc1e283c9068a1cc439a8dab0dd60d842fb84770c6e18aa2d9c53d0a76162453484c305e21204322862a8b530fdc29e853b0bd60e8c29c86eb1bde383c2fb818306c20d7431b81b708ee0dc431585a90b0d16be62b8a5718aa13e433885eb0a721b443758e0f079217cc2d783c28b6314f461c8c370ce216242f585390eee1bac38d8e0f0daa02ec2e085b107ee0d8423b88e7149e17cc2d7c6370b5d16c629d86050b6e12e434286688b5f14f429d83f708060d8423b8451089a18ac26184631cb9165e6158c490b2e16ae22985068b2f30f41378c470ce21624293c5f90f4a1e843d386fd0daa385c6f783450176166c0c2451f8c0e07fc1b282c88a1f0de40de802c89f3162462a44f187ca0bc226fcc31149e12fe024853b081a12341b483c3065e0f1c21a84be89ab0d8414c8344897f15644bd416982d207ea25ec58b0f71127e02a88b088fb175c469442b8bae1e3a0f5c5e50ff907a60f5832b03d1107e1ca898280d701ac3e843f380120fca1bec04d0c4d0c560b9850e8147013405143138a8e196a188c22f0d310c3e2ad8858828b004c0a242ef895e17fa166c015093d0b0e2b186a4858315544b041278ac6049a15ec63d12a10a6e254851e85130c0448c41d78026075a123c377047b149c2b941558972055211dc37f068505ae02a83c482d307f402680010216172c1be80f8828b158414a81b48287139433f40a78856029a09cc17502ee114c070412380920f12090c5510f550476026899281d3179c24884508167179c2468450814f091c2e3409388d6020e2f2844e80bb017432f86570ff101763fb8665101d016e2ef877680b3078c0c84033806601740b981750272024c05980a702f20c9c2948203010628b402d805910aa211432f868110ad016e0b981750272024c02e81790166029c3f9880102f20c9c294865f0d02200a019c17302ea04e404980b3014e00cc02e80e914ee016c29483270d02048c54c8a8d0b16047402e803302e605d409c80930166029c54c8521063e19c40908a9f0d06152c38141238a420c7c4b88901118604840c487030d05016e049817302ea04e4059817900ba029c02d814502461f5c3f9880109aa0b3417784f10285051602e817302ea04e404980b3014e05dc4108829064e14a40bb865f0d0220aa091c1b702f205dc00d8a07007200044b340e982f601740b981750272024c05980a701d2268c483890d0cbe2402090c7570cae19644b7411d9372199c2cc405d8a5202cc29983eb00ba05d41f88179008e01ec10181730272024c54c8e1514ee00cc546858b064e1a0453f85e10dd2152413687fe80bb05d4299852901660fc40bc804700f6080c0b9813901262a64546858b014e05dc54f86710b4a1e2c37585d90c32114c02e80dc8067179c0b981750272024c05980a7153214841968179064e14cc294831f0d021a0c2f28a9f0ce204744e383f11c2a29dc53f8281006504760b981750272024c54c86710166029c29985290242199408e8970824305cc0ba813901262a6433880b3014e14cc29489b9023b0fc408d8047040607fa059c055078a0f241df8203061a18140b981750272024c54c85b3081a08bc5438a7b0166150408d8a9f0a9615242a18a7715062a4c0df891a8237162411e40b38b1217542f28a9f0ce21662053c17902ea0f244d080831c2a268a02dc17302ea04e40498a9900b619c454f811d0b2e14842998529063e029c08d888310fe21cc32b80b31115046e29081730a6614a418f865f0cb2224443b889f01671a0c2d885b50bc615042a4860507d5029e0b981750272024c54c805b0ce22a7c08e85970a4205e42998529063e087c08d865f0cb21f94448889f014e1a0c05988948237087c0b981750272024c54c805b0ce22a7c08e85970a4205e42998529063e220c3ee887f0cae029c44588810d0602ce2d785e30a82152418683ea80b7))) (q (q (ReplayFast.packedGroup 6 0x6dc056803c83cb0f240f2835c901f0d7414c81f6900306042f1894e836b06d415481b08fff095c0f747fd83be09e40c747f9922a19e20f7c1b1036a0aa40f747f786f20d722b6c5390eee107437e86d51bba15b41a040698ed201a41a047e586f2066a2b6c56d0b451f761b8834e8ef70fdc0cd46e186ee37746e086c5030207dc034c59b0ae100c60348031002e399c00180490a7a14ec354848f1b4e11341c5c4ff11fd00c601880690a7a20f41c545b58292037a1c5c33904da1dec2da838b0b221b823bdc26d00921f7438587e5081a0f0c1e48711037a2d242c88b4a8103059c07d407b80f61dec04040698fe601a23fac28105c6037a3f9c0470b1d1e5e1bf87968f6739cc11d4797838e00b2352c17502f201ea34bc3770f2d0b8617182e10f661a5a34cc5891ce51a5e19282e305c2033403d466f8306009c35b86fa8c4706142ca8678837706dc0c140bb85c20b641df4069806201a422980bb0376318c3118c64837702ec29e81bb18d61a6434b41bb8cde02ec0dd445786ee060c24d835e85eb0abc06f41bb8d4a115c22a853d08a6113c25c844d08ee09b4160841d0bd60e8c29c8ddd0e36380c707818503060d7c10181b903760dcc17a47e79c761efe21c83ea85eb0d84160804703fe07f415c821f05ea068237bc6710cd91a9629e8453089e12e43df46758406046a337c0bb08a6310c3118c468cbf16344ca46238a7a113c293c4b90dd913de0c283658b4a1b5437b40bb8a7a114c2268477089e12e405d853d08a6113c261844d09fa0d942c48a690cee120c178436584da14f422784cd083a37740c28203077e0d9416c82c885eb19bc33686710d1e13dc17a867514ce172205dcc39186230dc2c486710bd614e438d8e0f0cda0d7c15c833b0236080c1df4069806201a46188c670cbe09b42d7852680d300c403480bb04da0e2c352850f0b22188a3cfc0471bd516761b881399bd600043cf40bb806209b46198c39186e162c09c841c80d300c413687dd0fca01a463885890da210742f58ddd0f0e1c6c0c2859b0b3a02ea034c03104da143c024859100d11f966248591188d1f7661b8c3903a704e40a8c589083904e636388de80d337ac5a4403180d204e4018414f82a2020209cc13908a614f422680e501c6053c19c854f002614ec0eb80f1036606d40e9823705951f6e0a7821900f51f5e139876e8fab0fac19947b3810210e403d44f187be13c2018c0690f6600c23dec53d0a7611fc4ad844c806301a43da80130b1e399c02480308b67004c085810d01e206cc0da824b03dd00c619c854f0f7a16cc1c5826f0062034461247bd8a7a1efc3de84b903b226623dfcc370dda30ca3decc31186e30cc59e87b78b160de43db47bb8982376229ac3c7131a14d2116c013051608b40d94625801206ca0eac00903aa06ca018c4df18d600c431247b988d2054407247b582ee1ed23d9c48f0f651ed60ba80dc8f67005c29e853b089a0b0c4c8845108d2256c27f832105e205dc06e47a1849a0332331c4e50cc51e7624886308f3708bc34f479786f22d1a3c7c22f03611e2e3cb81828eb3076401f4757856a1942390c1bd004d1c1e24785fe8d4b1a9462146f188ee0fb422846e786f20d0a242c015071a12141b646e38df6060a2d4c4e109d20f12034c5a90a7a01a441e845301ca052460f80d1189d16a62d480690692197a370c53d0a76153c53486a9002a123c6d3840708260db422684e1071a0bc21a4c04706911a9626f8c468cbf318c26f8c648b5316a4034853b0cbe16bc20686a88cbf19dc024853d0da20f2409183c30986131c2068a5d05e205b62418463089901a60b6865f00d11a662c58c708d2f14e437e8753106631c232fc453008e197a349c10301c5197e29e865f08991a4629e844c8b53114c2d486770a7a113422784fd09061a5a33bc04908060f7c1e146738e760d7a333c4830899197e37380e28cb730642e2c0d1187901a60348c7109be31ac32b80490dfa0d0c1bc84d59bd62d2a034c5c500d20b0426a403189be3144137803089ab14e437e834306f21354311cb490ad230940688c5489ab137c311862480d3012426a85891bd62d241bc81bd068601a439882031b4607f410f819c89ab012429c86d109aa0f2423b83c30806048c02483c30a7a37ac199844d08c60c82309c1bd0f9a06742f1c203119517166248c470b12178c312416d82da14f461c85c5186220f461b865b1862293c024840d07860f1c00a88da8b8b30ec29e8c370c26114c47380e30b8a30cc02486e68c27184c32dc4df1865184e024865b0a7a11dc22884b90b1219c42f586eb0e3617cc30986688cb7135432bc5890a71135670786fd09a9191627082f0875f1bf41c7c58d0a710e2e63584df18e10a16005838f06d905b619c854f02da0a141c585ab075e137c6328c5501a21c1c61246298406261c13543af8a76318c6358c4318a209bc1d784930bff00541b643af86e20e3c01681bd16890e2e19c854f0a7a30cc6188c370716114c246844c8717123461683d10b16293c6d987330ea20e2c0688c16871714f429d844d08a2138425c84c9075e0fdc1b488f307160bc22e3c6d7068505b6142816d18d631c4176c5ab09bd05b619c854f050a171c0b685fe85ab162c29c820d8dfa1d4c2c5820c82db16ac0b6420d8a7a20ca0b6c5650c52) (ReplayFast.packedGroup 6 0xff40cd401b82f205cc0bb801b0a52070c26d87e9103621c4038863b00e6022427a80b502b514a64b08ac0803705e40bb87fb104a006c4684473863e0c9c3ad84cd059214cc4b88529077e11cc0bb81730f56260407e47ab8f561d6a4c0c32d0fe2004c18f82970a0e114c30782830fda0004166897102be14cc297839d0bc20f0c1fb835d0e761d046d586c70e2a0e8423787b5094609b42fc897f8cba09aa3f8c7f10eb525f611787ce8fdb1d6c0b9817502ee1fb43ad817302ea05dc4bd8013065a0c7c14b85070aa6179c196832708de1ed414085470a8125ee3ef80fc8eb70c9c18f8033806625d416444738eb611ca43ec32d02f205cc18f8177001a028c43e47c98a5e05e429981770f920e7a4bac17302ea014409b497182ea05dc23680de87630ff434a8dc90761236623685068f5705d40bb87de8d5f155c3d5463f8d6e0092251cac90a5e0cb419881770ca22c7443a8a2503da0dec0e1881b11b2128c15286af0c7d21d60bc817710e925be1c38e2c92cf05e40bb8039007606dc1b8807092a30b342488b0482bf25440af8ae892c70cb40b9831f02ee03e407d8491052d25861fe8a5292a718e426d495182be2bc41bd8a1290eb001c01d47f182e605d40bb87ed81f61f7e22180de8f9300e40ec839c88e70cb40ba832702ee1ed406f846f050107d6009832706623aa410e408d88e619ec003847303ea0ee402a83390a6614a43ad83c90006005402a8003001a1fb43e4808d02de281a046c533067214bc1cf8055040602344a987f0811b05cc0ba8aa9149e29dc1bc813503e202323e4c7df0f92034455347c990ea05d40bb81bd0f921c423f6c055000625443f6495386f225aa4a8c0550006080c0098abd0cf21ce46f78aa5030a21d613687b488e70ce4299852907d507d60b98175006607d409b84730fbe281a3f6c01314111f7e0688a0e88e70f240b98175026e000c302801507ee1fe454380d115a902360bc81730119057e4b18a1f06f22bf2046c87502be1fb404687de82bf05e40b9815e88e311c423982f0929f08ec02f842a912b151c44a494d856a058612881ec800b00140b0494586e2160a305c3d31b8909d633e892304ea1a02258c4ab096211320c4c1d11c95061e0c381890c1501662a38058923f0c1407f467f85ca19fa48dc167001a03fa48cce110d05221e00380f88e3f15743e74615824a059a095c12b0005119e2f2860a887f15340c840cb887e032a0edc21103b60642211c305110d0b3e2b18248853b01246f5427588ce020a06cc1bf06ee066430a891906ba066c211873b0e8a37743628e03030615cc0cf819d059e0a742f7825f04ea1c7c35680d8923306642cd8614846f08dc4aa49158d6e1bf401383430206244e22980e282af001c085815689d70a544cf415381ba038c2758152845308cc114490d8aba1a742dc4907802603e2465cd351a420f645f345a98b52232a480c05503f923ce2df85bd0aa2391246dc1cb11b5096e02881f88197096c06548db8422089448f43338bca11342a48840813701f4219809b0665234e29f83c5089e114427488cb894a14d2420c84106a5230e1e98dd891630f4c1da46898d120f8403f83c690830d54344844e8f0b0d4c1a884a50f09083e13f820e88eb0de423a403180ae00c207ac55b01e90926004824890532104414475980121d6230dc5d70c351f6e2ae8944890b011c3ed437d8aaa1212142c555050901ae035800f06f920ce2c588329157052409a42af855e0a022e9c22f0aba06c2218c4310b7108a611482ca84b309642e948a789f614c2451c6d70475227e1bf81c7101522760df892e91371b142b84899881a39a244bc43b094e0e7a349c26d0d2521ee2a3887a8c4b155c0ec8624813b011c04e489583c6064a407c3771116383c37e880e91270ddc0df8070912307444a942f38ab20bca43dc55710f51bde2c486f691171bec38287d09113380c3e840cd84ae0332443c2a9052d221631e8e230595220e1e98be8910306dc0cf487f8e0a067a3bccac1013a2f9a31ec2150ef1092631e82488da713041da42498da624940e789130366064c1248303114a0b2a43dc89303a2064c4a6819090f3176462b4877914a007228ac60b0c060ac428a48738bba33a2432c5dd18b1218e2ee8d1c90c317746524801990e151c664456d87b208242b6472987a2162c39444159b12150c6c64409882a102417847ff8df61ca637e87530e520d023e8c1bf1001105e1378d8c81eb004420b82390fa21d9c43087ff01e92186008841704721f443b380f5006a0daa42ec6370d0a18aa42dccad0a92332a155c2ab0ca10b5e1fe82d70d2921666b8854d1a05215e0ec876690ab21546c985451ae521562a185491add2136681854b1b2d212e4268547109521364268c80908f211c2a3854b1b2521362a18c849097152c66346ef9b22151c681445b8dde116a424cd910a86365a35ec6bd0df5211e68285431a0121166608543197920ae4158c829083152c2a48c7a907f08d4052483d99e2152468548399ab6150c6af483797a615245e4436787ee0d9a01ec03d00c520d65eb854d17d520ae2a68cac905332142a68cae904735042a68ce29023204420e46a38d461bda410c03901b600fa40cc2551c89205e1ec81f6902b08bc0a2481383da063a408cdc103ed1fe61bc87f8807b)) (q (ReplayFast.packedGroup 6 0x1bc33f8d7917f612e46b785df1bc51f7e1eb8dd88883197c18b84770a8603442208cb500de11bc24884b91992177c3768cbd0986162429c8e0f0ede2d6c3eccdeb021601242d1c90501bd110632f831708ee150c2a485e90cfe1f4c6c0884700de120c2458419098a0bc460383ef0bc20f641048589083a14e435d8dc10f0e383c03183410b460d8405683710b820fdc22047d388de197c29e844f0972178437647cb845e229c3ed465f862e150c2a485e901a2197c6bb8cc500de19fc20c84b91092303c2f086e18b1a230a32fc317091e0c5c2a585e901a21b8441e8c8319f619fc32f884c8dc30c5c29e847708de113c27e85e901a21b8465b885b09060ddc1af873b1c1e37040fb83c90f9632fc1e98bd1008e222c2c78c928f97113c26182f108061492370c0510a920c5c23b867f0dc235c46b48deb0bc216345ca853906f61faa370c31708de19fc29e844f09721b846c185e10b1a10644618c028dc30c5c33f847706ee0d7c39d86b30cbe10646f58e7d18122e9c44f8c688cbf0c5c23b85e10cbd19fe29e84cd00a613d4227467d86ee0cd440b46738956037a300c37f038e1b8433944199cce05240778418833b0674045c08b0049106606f860101b90b3629e82cd08a1042627f8109069e0d54217853d08321134261807e85d70f5c08d42d985b20bec1644143828619fc17580e480870114021816685d30b2417e81fc85bf19f417482de8f930c2c341459388ca0d542328592869b164c1a6432d85f60cb23c4c5370f110c5e2f28316872b0e5471647bd801a36d23dac48f08951eae2818166896b13a421a82f080ef10e403b42b7896a0adc326479585b20bf416546df802e158c0d886df128210fc294c3030a511e160288e248eb7060c1a1826d12250cc61088331031d12c622f84b3096214f41a9433388d60cca050c04d02ca058c05082010d3e0b223acc55b0d511d3e5b98b7f04de2d8a38ecb8106ee2e0a387c7950db30dec1bf8d3c8d8711c41a9420b880e0bc20e0c1bd0382082a35ec71d03091a9648f81668d1313a407242f585ea0a0222dc45b0d85006e236801a8cc308bc03583150aba08040fe81b112aa08b4196464581a232fc23b85391c1e0d7c1b880511bd62e9c1bc837b1ae238b46c8423f86f224ea080c0130bce0a542488101047e1142161c5630586264427f82f080db042c06e806d05ce054a204c4ff09c2117c20482f1064e1f2a31dc555002a1aa46d3848f06fa13fc1c58991098a0bc22fec10b01f517ee14381a11bbe09aa2d6cd9704de340a2d4c42d07220d421c5c44d071611422bbc5e50a6b11ac00d453386460ab40a9452f87fa1a546e984770972112a00dc44d00362102294c01b10ed08a600d82288a43006c3c24471803611c227ac01b0b5113c600d85348667006c19944af8036234a251c01b0d11127e00d888488e7006c43d409d80360272204c01b08110ece00d84f08763006c4af42278036089a1c1c01b0b590d2600d85fa8663006c24f432d80361982194c01b10d1007600d801c81d7006c075407f803601fa193c01b06510bc600d82f08597006c165431f82161d62166c015056b006c29d836f09fe264422687bd0c8907d629d85890ce217642f586eb0e3617cc42e866882f314ec0098295036618c42bb82b50bfa12bc32840cf87060f741e18351000221ba03bc077019d05de35e877082eb000401d41738bb21bda0afc5e11bb1056e0278958823f082408d40ed845e07f205ac3710059028e1b88146811b162c387407587a60ec2019c1bd030500862f2844c80370c9c18f803300360b3456a8075141e008402a8327063e13344b882c9159e08040ff8379043e02341e183f701460a0c36c822f156d028e0b9817502ee25ea03ac1590043006c0108a37008e01d46f58a0e80eb006c0108a37008e05e40ba80a315aa01f41e48adb00ea295c1fe86a515c2162c1d9874d1bba385455382030f9a07d455b40a3803600841a48a368043006c010807514ad008605184b900362b6c290817902e614cc0bb8085059a2b5420c858d07fa02d41db80fd01f61d3c1418013000e36ac6d18ab7141e067c057802106b9028e1668173003603b455b801302f2028c52b897514fe2b6c290853315aa10641fe811f015e283c4b887c910e903b600d897514fe2b6c29081730a6605dc0cb80ed15aa01d452b841907fa047c0578a0f000e221c07d828308ee259a08fc17902e605d43ec87e3023e201a03ac17902e6013411a8074826b1d04392860c804300843e940b588ee006c16682d715a9006e00d82cd02ee05cc05a800701f6124443e8a5d02b6258a05ac01b059a05cc0bb80b5120e0a5409a815b81a22a1c04285210a660c7c4ba896b08321a0c188413582f205cc0518a5c816b0b3400d8a17065a0c7c55e80b502b60a5c2f381350e26368c2f68afd033e06f43818547155104d64b18001059a006c55e80b50bc205cc0ba80d1150e1ed409a826d057209aa0adc01b059a258c000817302ea05dc07e87df02e605d409b80d1150d02d600d817302ee0a0c143895101f9006e0b9817502ee1d6c00d897a8113110c07e401b8fda14cc2978971059a0e7443a815f08e61fc4009800d0a421064068832d066207b418f8283052e183c283845308de128c00d8af1161601cc531401b8036284c50d8a0500e7) (q (ReplayFast.packedGroup 6 0x17bc36d408b8d6a36ac1bd808b06b9016e02d8589017e15342a2826303ea012c6c888590b5a0b346c180a7020b01446f58ba6817f016c13181f500f5029e0e3837b03061bd46d586b50d9a0d7c01380250ae215cc24c82a5020a029c35686dc80f716246b8405b83ea098c02d80bf10aa176c0258419038235bc2a38ced04de1b940c181850406082403d41c18bb6098c29e85450a9a2c245868d011c3609bc25c841d0eee01446ee8e171bd6163c0c181850dee2e9469981c50412081c15f81c0817f02fc2a282cd1b01016e13181f500b602fc166854d04c6012c29e8d831b0a33dc2ed826f08da11342e187e8817f0b346b2405b8832098c0fa804b0a7a016c70d844f08a235cc2f0845308ee124420e83a11aea1b1c3d483d480b7098c0fa804b0a7a12e402d844d08a611b46b985e1083a1ddc33886c71c2e1f64336405b8972098c0fa804b08ee016c6b985e109220e843bb86711aea1ea470b87df0cd9016e0fa854d088611dc26284c904c6012c32f8483092209b4178834b0bbe016c20e85390daa1b1c707835f06e20d3c1e483e7017e1ee468240bf883a37743748183041215ac05f8c0a869715340258d070bc21ba410182090696303220cc26303ea012c29e8d971ae2176c23686450899098e29e84cd0cfe11420fac1f504c61104025858d0a7a386c2368e7d0972113423b82d718e2176c20c44418b1a178413181f507d60ff473e8c5c87d714e4707853d1ba605541b0426383ea098c1668d6884c707d42a68545009614f41668d8d1b1233ec2ed826f1c3611b425c84c9098a1134241858d05e210746ec8ddd0792060c1a781c707262e7a0fac1f507d637742c5826284e3004c73342638bc210720bcc53d092205e428341f58a5e151c3e9858b009614f40fa82710922141c2288453097217846f882630d1109c62c587d30a5e151c0fa804b0a7a09c46bf85df1cfa14e462f8e0f1be2055434a42718b161f4c297854703ea09c4229826287ab183412f842a84c7162c2ed87771c2e14e4707841d0d8e1e1c29e853b0ce217e413186f70cd612e4342845108ee0d841fb83ab0e56167a138c58b0fa614bc2a385db0eee385c1d087a90a72383c20e86c703ea14f4227844d097211dc6ec8dd306be0f541e683fb0ce21bdc13185f9093a11643ae876d04e2176c33886f70cd2099c15f868f1c42183457786aa83eb0b34025853d1ace35ac2ed841d07421ddc36387a91c2e07d46b685f308a6113c22684b908ee11023efc2670c1917ce31c85db0ce217ca0fac53d0922141c2288453097207d2297c7d30096153c29e83a90c7633ac67985db0b16107429c87770d8e383c70b852f08a61f7c22884770d2a39f461747df8bb612e43eec6710dee1f6613185f88a5f162c29c8e0f0a7a113c29784b9185e376400683d71cce2f623e9c58b009615142a687d308da197c166850704da33e467e899d19fe170e33885c308f91f4e73e854d0a8a162c025853d1c3611b432f84b9089a141c1368477133a1f646f887d318711f6616b8c348fa7162c6f8841d18761b1c3dcc67108f90b3624782cc8adb0ff445043eb80960fac136826504de15b432fc53d1c3611b422680e50257038c077812a8adb05ec2c583a90a7a153c31d8d6b0ada197c5fe83d7103e0ff4344ce7d18bd197e02285690b1e2e5c3e68d268adb080c1048bfd02921a9c3dc87e687d70ea402581850306080c104807b0ad90bf611282ca80f715140bd82fd008a15a40a486a71cfa38ec03d8439064a0cac1f582810d110bf62a2805103fe07f46f582fd058a2cc40de8be303ae089451c456d82f6012c29e854f0696386c236856d0a0e177c2ed8c148adb05ec2a781b70b1615b40e384b90a7a0d2c73e84c9098a11b4226848f0cbe042c00383b08cbf2ccc6f88b2a8adb12e426484c50ad90d2e73e80450ad20524353807b06960c94195828101c915b629e846d1cfa113423b8483091e0bc42b68c0105ae2ef22b6c3e70d4d149e26288268883183413386f6856b0ad422844198a72376470783c90fba0d7a19ac2090dd1012e32f856d0b16149c19a83170a92123c248804b1ada01bc20c85df09721f7c5fb404b862e15b429383350882197c23b854900de106425c85e10b160b5c6ec853907ae383c5dc835f00960dec6f58b308adb0c5c293867f066a110432f84770a9615246768419091e12445fc8d651aea08242ef85890dd2107429c83a104be377470787a90c3e38340c04527866a110432f831708ee15242f480d1091e1244037846f194e32c425c85df0a4e32a426185890a72383c1af837b0fb22d52293c58b1bb237c41eb8c1d0f7a20da19ac4410cbe0c5c23b80d10fa615b41e88335091e124465d806f0bbe149a2b6c7d30882197c18b84770a96034424784910fe21fec33e8c7d1976177c2b647fb862e124424787d30882150c2a5854901a21fec63e8cbb179601240018deb0b1e03dc0978b5703d232340e3837f050e22e23fdc3170882197c23b87ec8fe30c5c24787d30882197c23b854b01a232cc63f867d0c022f343cf8b588fa7110432f831708ee1f4c3f6c5e10b1226523e9c7d3062e19fc220865f0a961fa42ef848f19ee10645ff856d8b1215b23f4c491091e361a3f1c5e105a90cd61bb833503ed110618b848f0cbe0c5c2a1854901a2110465584910832) (ReplayFast.packedGroup 6 0x11b422685b30c371fd4071461985c60a0230bcb511c3611b40038deb0216038c06f803905c6019c34544db837e11061438298871f14f441384f085fb0f64138c20909ed02fe1bf826680b7016c039c0511bd5016e05f826300b60e3c23b827105fa11045b58ba7009602fc1318ba90bb601cc02d853d0b22114c22784b90d1e162435587770676014470b811b13121bda220c547174e1fb45d242fd84e20e3c2488477017e01cc131805b06f20bf435587a50f5e178429c86ad0cae1bbc6cc841988fa195430d42fd80b609c41bc80bf00e6098c20c86ab0df606140c18203036e06f40e3853b088234cc00981b305160bf2220cd3503ae0bf220cc05b04e20de41c7849108ee02fc03982630096081c26d8c0d008a11042c783c9083234e226dc05b0bbe10561bc876f0d561cec37d85391b82188a138c38f0922120c05f807304c6016c02585e10fd20b341318b9b1b0a0ce429e841508a6113c1388cf70a8e360c3318d81025e1924338837f0c72269a138c2711b050ebe31c83ae84e316243728185030608240de8bff04e234aa20acd83129e19c46c085f90a8e1e943d38cf70dfa37bc0c28345040608241e486a717fd0e3e05f8073059a098c02d804b0a7a113422985e1071e36145cd8d830ce217e437586f90e6a0d1411d83c907b236045ff85470d4e259467b438f8096098c05f85e10a7a1134229807300b60e3c20a84298b122e9a20ac263017e14f4226845300b60de41a186ab0e621c5c3d28dab06be105424c8263017e178429e844d08a601cc2c484290bee17e431b865d0c3214ba24cc5891b31105613180bf0bc214f4226845300e6162420a8429909a029c42444158bee17e430b897e871f14e42f586ab0dd60de41c788df17510e3e1bc8ba6817f016c29e80bf071e105424c849108a239f426d858d0bc210a226dc0071bd604c42fe44158bbe0e3c05f805b082a15a4733800d0b1a10a629c83eb0d560ff41bc8b48882b10542c683ea882b098c1fe84150d5614e473e82c0882b0ff41bc8415166e10a45df4499871e02fc02d849907a617842c6853907d61aac1fe8379182615a4733800d1699126602d85e109b50e3e3f1805a817f0b3402d85e1017e0e3c20ac3d309b50ebe1bf81c70306070649e8572817f0b342f0805b1cce004c05f82d51a5d02fe025805b059a178405f81c10a8e15a416a8b9f1b120dfc1338d8f0a0e114c1d7834284cf0a1c4a941c185aa363205fc073059a016c02580bf0bb6012c02d82cd00e602fc20a826705aa0702152c58b0a7a1244322850683830b3424c82830ad2011403982cd00960a1c0e081830df21bac32f8453054a399a32fc5f70c6e363c297c53d0a761e72133c41504ce0a0c166853d0a76399c0098cd5050e33fc248863508a21a1425c858d0d911056166805b082a0b5467d441580b60b5403982cd082a12661388d2e882b15a40e082999d06060a0e0c1bd173d02fe2b4804519fa1264733858f001a34c414c81bd08a61c4401683d106fe1052039c2cd00b6012c29e826d04be099429780bf00e6070432f80450d1209bc73381490c82163c06e84531a6203bc22884b90b1a37146e383c9082a1a9c101889c8d130b3429e8e670292190406e845301de114425c858d1b8e33ea32fcbdb04de30120e0c2cd03820e3e16a8c028383151c16680450ad2000c00982d51b1a34bc6c481c1173d01ce05f852f04ca016c0398547071e0ddc1bc865f0ad20b545d6465f85aa303a322c3d108a611442d6c4b91b890e3e355838e80e702fc297826504da016c02585ad04de1914039865e8c8b191432fc2d5182119161bc856905aa2eba2d6c0bf0a5e0994136805b009619141bc85ad0ad20b545b7464580e616b616a8bde80e7399c320800d08a601cc01840bf8a5e099412f826300b6012c2d686450cbe09bc5ee85691cce2dac009837919ae1aac05f85390b121bba32fc263181634142b48e671752004c1bc8d370d5606f443f464584c605ec2a3865f0d56191435685388cbf0ddc1bc8c070ad22e92322c0510b1e1aac382854704c637ac344868f04da02fc0cf8c070b8706dc10b818e8b5b14bc12f82cd04c6016c0258d850b862ffc2a380450ad21912297c25f059a098c02d804b0a5e16b46c285c300a2151c6f586458b1e36045cd81c11a5516b6297826504be098c02d804b0c8a05ec13780511bd62ea41bc86ab0a7216242d6464584c6191432f83770d5614e402886ad0b1e1a62356c58910991aae29e8e0f0dfa17cc1af469980a21a2405f8deb0d1f195c5d346898cae34d232fc54704c61bbc1ec80511bd6197c5d2464584c634140288deb16d60de43228cd7017e1bbc33fc3d90cbf1a6433c464584c6341419c854f0aca075c37782fd07b219d22f9c47711ce0d0a2e1cd8504de33da297c05b07a6099426dc58d0a7a210a24ec4b91bb112666f58ba085fb01440ff81fd058e0b1417e40b5816a00ea0a5c32506560a02092c10b01be038c0a5812505020a9c44344598aca153a220c17b008a15a473386a7001a080c14c84530d7910661bc81bd10090f561fe84bc8697162c1e8881085eb0f4417c420787b2081a14cc14905321902152c6410292003414cc2e105e9081e104894283eb0fdc1e4819883cb383c37e835d05320d020e2c3a1102236ac0f241c186fe02fe2f684db0e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124415280ff01f6114465982078526140c47d408180b600ec00382cd0a8e01e419c853b06ee1aac382819f040e073c49280b503660c0c11c810b0a36120c0404207823e016c02580d1192a176c32b411f8076151c03c833900b6034466282cd196e0ddc35587050f06047c66684910a0e05e42318c93014e2d742e580b502470a0c44040a7838617b40538572823f0344025805b0a7a14ec01d8547198a332c2ed8079059a32dc1bb86ab0f5e1e0c31c85730ade06dc2e0811f0c1a11d430e411f85060a1c4cf8c92807714f4025805b007601e419c854f0246047c0eb82cd002614ec068831f08ee081c1a184530c36040c07881b3036e137c65b8b5d06be24a401344df8076004c025805b00f20c7c08f8477040e0d0400180d102f210ac16683d107b2110c1af8e0f0cad110e659804917950c7e01d80d10096016c0bc842b023e01e429e844d08a60d0c37e8657063d10ae2ef85db199d0c7e08f80790a7a1134229803b0026016c025853b01a2320c665826f005a06dc3c74207823e0b3401d801300f2016c02580d1063e32e463e8cb704de081c221431f8e6236ac08f835e8247004c6f5810b0832076401c803f08c611a421e845909160bc208fc04b00f20ce42a7803b06e20c7c29e811f089a114c166807900b6012c06884df09ce10ac166803b0026016c0688586823f0b3401d801300f2016c025853d01a2048c20c84df09ce047c2c3cc7d00b6012c0688cb900f219c42c482fd088723745e5411f81a2012c02d8079059a14f4091841909ce137c23b803b00260de45a78b5f0bb60b5408f873716b1048e025803b00f20ce42a781d702f21ec4241848b06e20b3402d80d108a611a422182f1024617342c34123836e076426f84e7024610ae1bc842b169d048e63e871107920f641e88bcb024632ca273c4e706f232e41378c7c89cf2d3c1378b5e89bf32dc1bc8b5c88eb11dc342844d08a61dec2db4459821611442fe80950a061a9220ac41506ee22b220ac79119690ec60a8844c8077012c03c833908b200ea1c7c25f030503de0db80b5800e042c1ce40a7850618dc297403b859a01e402d804b0a7a034405a84770916120c24880f7007632e465b85db04de164416a84531966113c20c84c3082a19dc178403b81ee02d42488483091611dc053807900b6012c29e80d1071e001c085841908a611a422182f107620e6c0db803b087210cc1e084e700f2016c02580d108ea060c132826f1996137c422447580b6034437a8ddd1b46067c1348287083a33342c58cc2871f01e402d804b01a217dc20a8617071e2d7c2ed82d516b201241d983c307ee190c32b438f80f20de40de84750d56097c37140f7816a1244241848b08ee0b3403c805b009603444258c8318ee31f4400899d050e0b5463f861900920ecc6f58003071e0f0c5a780f70cc6130c03f83790ce2252a30ccc8317860f6430c8159169d18663b78ea30cf11056166805b01a217dc20a8cb716ae2f2c65d81bd04120a1c497441580f2016c02580d10c322d7c20a8cce8c33034402d80790c2e176c137811e8c2f2d746668415850e11d208fc415165a0f6408f45f7859a01e402d804b01a232546498b51191a176c1378414818b0f6436840b58a7a1134231845109c2029c166807900b6034405a80c5169e212c6418c7d06f2176c2d9c6ab0cad031629e844d08a601e402d804b01a20314273cc95192611062ed8626818b0b3403c805b00960344062826d04ca09bc6658cb90b122d7c29c8379037a2452062c53d089a114c166807900b6012c06884411972031465b44418a1e2d74215cb5f018b176c2c840b5800e042c2fe85030d4a0bc4062839b0075029e16680790672016c025853d01a2331c6408c91196a09bc0538451089a138422984630a1e2d6c003810b0bfa0e7428186a5036e0bc406280b4814f0b34068805b196a012c663826f00f20ce423b848309223324143847516b6001c085839d036e0a6203cc05b009614f429d80d100f2029c2a2854d198e3204137846d089a141c20c8cc916b6054464883bd837a11020a8c0130b66038c06f88a50c31029e03c805b009603446578cab0bb6151c6568c7b0b1209bc3728183030a08245e488dd000e004c5aa81bd191501e602d804b01a21594053882b1052176c16681510a9e329c2c485390742383c3d483bd08ee12441af8cb106e20dec3068b55050e042c03c8c8a877b034402d80a71052176c41585890bd61bac3bb8e170a7a114422684b908a6176c3ee4151859a176c068804b00b614f42a6846d18fa1134283841908ee321c5a7837b06be099c6d58c770742163c2c5805518fd029e068804b00b6054442d85db04de216c16683bd194e10ac0538b5488570b340bd85650a7a001c085841908a6118c1ce81b703061bd437c8da30dd610ac2fb8cb10c6e05e429788b519150e7601f8039087a0e7220cc10b000e113c22680e301be122c17184e705020ab41d843bd8a7a185c0c1846d0dea1be46ee844d0a0e1ea4375841d08ee1064666415182f60344025805b0aca14f42a781511c3611b416684b9089a141c65c8477199e177c2c485391c1e1d4c1af837106f60d3c5af83c91bd60ed41de8cc082a31594025817b0a9e034402d85db04de185c0c18ddd02a1185e0bd85650a7a14ec0db81c7037e185c00981b30516) (ReplayFast.packedGroup 6 0x14fc2d482e50c05139627184e90895121e21c87a088ff117c36e42e585ca1a02200c46d08950d8e1a481fd0d3e0c7410e434d88fe121c20283c1090e11fc202840106c617cc36e834c8783033c36e83c088cb15242f2851509ca024a1f4c2f10eea0fa42a283a487d311941f4477588ca1dd23d8c2b10f611f766c88d010412301a204c39305e110161f08408809f013c20247d98b260bc20e0c639038116b6283849108a616b434447bb8bce006a1c6c55513220e341b640f58ac202cc24680f508991ee602984cd095d1aae2c48b888caf1aac32b87bb038e348a12cc57b04b11d8e2a3809c817302e43b187b886d3146c27e83a706d11b7626386dc8fa7140412747bb837a195a3dcc1c30ae110362068758871b0e34178430386060bec18e8319043a07e20e6c1cb039a0b2a2d2c3d10b491e9e29d85b90b76142e28586828f4b2f242608bf881eb005c07a4687932e24cc2f889a6826b04d43d145c98d0e17223cec5dd0b1a0e8a3cac6d90937126c3cc46158216001c118803f04ae02540f3831b055a185406e479188a63a9a126c339090602d206dc477062d025e000803f0072025c12680da89f713ec485836e8ef707ac04982d788ee12e416b47738bbe10721bac45506ea0d0a382c6fb0e0a184a356c03b10710f9e1f3834e895712ac356476d855a1e523aec219008e07fa064c43901911d6e1ec820902ee25da39ec047042e03b239ac54b0a591cbe02288aa8e3b0dfc405471780aa07f434f8255103219dc10e47118c72175c49c46f9881e0bc21f4c3e9069d1bde6f788888ddf0cac191821d0dc70ba40ff46dd89860bc236dc26f0db108f61bd81c30d9a08f2329c1bd053114162e78e8a893f138c05884ce8877141432943b989fe127c27183b911190b4e14a82d281eb13844ad80f4873f160c21d839e827f0ddc09f88e906bd1b660e38182828713940a145fb8bbe17ea34dc5d70e5d19562c58dd086170854185433186560cc2161c6d90e39026e000809a84a3094473f40f5802e0b0a007c00f01e917f62668654896b001c2fe4225844a2432196c2a90659127e25684b4887b155c34d42378aba08da18ac06b0629033646d849e806b10f401a80cc86d715541b546c989520bc2339c2090f990c26184830301f1129625286728d7b37a42bc41338a060bfc09981668d5b138c27e82f08d57195c5c981bf16e91a8e3f582448d331324178468f802a2642262c4c508d2112a344c5e708a107161bb81c48ccf09fc07240a586f624fc1224077846a01340fe8077014911ce00984728cbf052471d43878d6637746e0802702061d6a1b5c38706d508c6085817480cb1aec6e08065068a04f4118465d84121dca32bcb6719de070c66946278d4a03ea249cc2f037a2d0a096c5db04de04b2204c3dd05e10ffe1ff84930abe179c28382cd1b4e1024313465588ea3ad2067c401019d192613f8931041e253430442b58a7a0ad2322c14901b9190e1ec82090e7a0d122f9c48708ca0bc22d4c53b0a7e1822289c3770be61e8a202c40507850dae2a2836d06d616a42a285128c4f00544ad892b113218ea311c4770c450d6e1bc898506b60edc23b84b90686188e229844a89e313c422846198216221a30bc3d30b1a1b422fbc69106a5082e209820a886713a4178409f8866027a0d8cb5907a22d720d4c53f0a7a06cc0c981b1035206422e8c5d90cad136626086ec86cf13f4267428d8ac2073414681ae85eb162c17a40ab81560d9c26c45cd87fa24841aa45b38a0623d22c3c55f091a14be2288529889a14861b7899109fe13844ad82f086170844165830106160802289c5050a41139e1fe835c89bf16242ec86a28903179c227844d098612041784475800211b470d853d078a11d41a944a38a1a05ba23ac3470946112a221c3d90cf1027e04f87a0871f175c31c892c803b0a9c18683bf1222007219ac2a7052e0c6414041ab8b1a1eea0d4c1a9035614a216ac2870bd90a9612785d1119909a621a83a484cb217c11481fc84730dec2898768840f09a4132829882f306fc08fc3a1083a368c6ee838f033d02062ad85fe80f3162c19a405b81c60a9c30d404b821e168a021c0150bfe17f407d810f074d00ee040803b0a8e016c02580d1198e176c1668cb500f2010c20a85b3023d020602d8079059a00ec2a380d10086105408f804b0a76020410387050f0608e45ac8cc1054a330c0bc80a7191d0a9631c82670ae6323c0db897c8473047c3f18078840f1aac1068cb281030344025805b00f20b3401d85470086105408f83a901021bf43558343068232e45ab845307b2141c2218cbb0b1e099c64640818bc2195c08f40438102177c307803b000e000c166811f0a8e01e419c805b0a7a0344085820708ee122c24180b5039e062c0ef82d5054a03e411c804311f62f3465e867d196508e601d80070006047c2a3807900b6034411c42a58076001c001811f0a8e01e402d80d1052e08e618c815300ae012422187ed1979081e003844d0b9617f411c8305039e077c14b40818076001c08f854700f2016c29e80d10102332424882a508a2172c2fe82071979020603c803b059a151c19c853d010206dc18fc0b50cce08e623180b4810301e4068805b023e08e41bb86ab0f06001c0408573050609a431b82d50a5e19ec6614239800e0b3429e8cbb0216)) (q (ReplayFast.packedGroup 6 0xc1401c8335052e025406e832b00ce20820eac503096904d6038831681ef2d640518c9d00e20c5c660826f0ca5028e1438c9c80e3124405180f700e211dc05b8cb3198608ec6608135195215340ea8cbd0c1a1ebc707879916b209360e780090352006a0eac0a308e601c209ac23b1982330c05180f700e211dc05b8cb303aa0af409a8cbc83ab08ec66083391986028c07b807108ee02dc6598b5906f21dbc753874108a61c943068321197a151c0ea423b814617942a5823b0a6a32a211dc0a300e208ec0e7820e84770ce4051854b0bca02dc6598cc301ee01c423b8b590ede1cec3a08dc10e4a32742ef861f0c6e075465e823b08a609fc30441d58aae07442bf88970625028e24880a300e20754654824d193a00ec00d846d0a7e0542126c52903ab330c0518cbd01ee11dc05b8cb303aa04d466041d583aa06dc12641d588ee31fc0518cbd03aa2d6405b8cb308de0a6c22b424d88ee31fc0518cbd03aa2d6405b80a304990a6e13688b683ab02dc2978cb28147124463f81d500e2155c23b80b71966330c64e80a303b202fc660829b059e23bc707803b128a0d7a051cc7f03aa2d6407884db014632a4090844500b5028e26d8cc1193a09bc0518cc283ab0ad4038855703aa06dc4cf41d583aa32a405b8cb309b6330464e826f08ee13420eac4db1982327413780710c4a2d64051c477014503de038828301ee07540e780090b29075607b8c9d00e211dc05b8cb316b207546608563197a1e641bd873b0d8a172466185e70ac215042a68cbf0fda32a22e4c28311aa06dc00985958aba06ca2b1c283002622420eac0f700e2157439a40f781ee32a414185630b2a32f4038855d016e32cc23b8c7f193a3304137879516b201c40ea846d0216186a20cc46d0831165663f80f7195201c405b8cb30aae158c6608283193a09bc23b8013036606dc268c1830dea36ac268835e8ac703dc294c333195103de63f8c9d08ee02dc65983390a5232f41bb84911986158c660826f09061e545ac80f70aef235449e81828ac7327401d85e500e215742a0452f8c0232fa294cc7f050632740388477016e32cc2ab862516b2136c660826f05061dbc39d80131bba1e2a26dc07107ff155c05f43898bbe1f5a051c0b719660de42eb876f0e7636ac6ee8dc1074206141a08595197d01c623b8c8f071232f41ff8c9d09b632a40388c7f0a52330415a80b7196618343d78e0f08da028c1af452989b632a423b8c8f071232f41ff8c9d00e231fc2a6857680e302dc65981bf00e20dc4236803b06a5136e1ff8389197a02dc6598c8f08ee0ddc449807118fe06dc1078cc1026a0ad21ffc3ff191d0e261c48ca9092202dc6598477198632fc2c486a309a30dc441d44ad88da21b21ffc4ad19390e2664783890aa2124464e84ad061e33042a38477016e32cc66184d116b222543d882cf07fd13461bc82cf0d4512b614382b4873736ac1cd43ff8bae23bc1d08e0f0737368c1af896d033d0e262a882b518fe323c1878cc1193a0e242298441197d0e2623b830f198231fc64e8287016e32cc1378299036e183c1908cbf0b121a8c01d894486430adc3d880e2861f154405f42b58922330a151c39b05e102fe2a1852c816f02dc65e80bf19520ad42b1848f024e0e240f58371193a33041518c7f0dbe06dc167838f061d0b3e2c48cbe85472d6436d81c70dea1b3446a82a2856b02fc65482b50a760afe29f801a856b02dc05f8ca9191e123c65e838916b207ac6608c9d0546099e133837109fd02fe05b8339057e02fc2b18017091e049c15a82cf1256148c28d84ad111902fe15f80b7197a323c24783ff0abe330c18b8cc1193a02fc1904455914617b21ffccbd062e330400a85ff06e20ffc66185070a4202ca1ffcc9d0c1e0a1c4a983218d922d6213bc5e5002a14a413b42bf816e32f463f8c9d057e158c2af8c8f091e330c18b8cc104de136a15fcc9d016e0afa187c0f519850afe65e8c7f091e0afc00b89910672003e00782370826059c02142bf991e123c0df8317198209bc0c186f5059a17fc36683710ae6150431c85e719850aee24780150a5d02de64e848f0c76179c66185551cc60df400a820b000611a405b8cbe85470ffc66142438bca18ea01fc03f056e160a07ac5e701e900462478010816f0004187836b195215541be8a8b151e123c3ac87b5050a0c5c1b68011041612e41908b5919820dc461084d101be0394081826d0ce216242ef853909be1ddc2f586b70dfa0afc15d8e170dd6009c01183430cd217d41518243016e11542e446c9859a123c16785cb096a0c1414b869984f2214a230c46109011a4623b87a285eb0ddc17a40b987ee02e2340c58b0bd510261cb84088b8f178463c4433833e0ddc2e3442d885a10ca335c2dd01b9193e27e86c88c572cdc5ca83d3174d180e700819e8bef179c22784f50d1117ce18281310f550aae31582ab0c69104e2098e68813f027c29244818bce1204263844e8b53100c37c407f878211b403f834e8b27123c1e0c46d0d220d521c2c3850781161633585850b410da628e83688a2b130c2c943278a4a0c9c0b5445f87860f1420186dc881714fc2dd438588be0e141a743c1819e0f0436e840b0fb10d1e2728435068e0e1434c844a89ff11b42fb44e3880211b427184ff111913a629f82e50c9e0c8c158891c85cb) (ReplayFast.packedGroup 6 0x17742c6879d083a14e43798dc10ea608ec08385e5192a09bc314811a820f20cc01040a198ee324c01083d1191218ec3548dfd091e00542f2850d0142059c64a838d06320c6c338826f09ca09d4140893481ff03fc1418021052a041c2c681b10bba1e741d08def1c061bcc123839b0bca05e41548cc68363163414185dd0d7a0daa083c0210b1a1774010829505060e846d1829b020e067c0db82cf07a20f4c3cf8bd0820f14e43a9841d1b820e8c37983a11b4603ec0108b5716a606c41a088b3117a0e6c02685e5020d0c4e4198cb6859f10746e0859d06810aa60d0826f043e0caa14dc41d1b820a0c07d848f050a17fc0d88764852b17742c685390ea610746e0879d1c060a0c1548c7d0342087c16785e5190a0cd464183d1023619e41018b4f01ba07f207fc0ff00420a542ee829b0b1a0c4a1b6c3d111650a6e2c6829b0a721d4c1b581bf0a220a1c4178ca086d714e464f8cc5050e03ec5ad800b0e510c86354848f002a101c1b685cb08ba0e9a15ac57916b50a560108c810bba320c14a834b18f90a5664085dd0042163420e8dc11906223c14a40ff804217742c682b501fe0084189c3a11b460dac1d186f31bde0c4c042832100760a1c47581a1036e087c2a085e5065609bc5af800711ba055c0b4431387361794189439b8742368c1b585390ea610746e082490736001c419839f91ba2f421cdc5390ea610746e0883316b90dae0de88eb19361edc650432b84d6061415c820303f50c8664d8b5307fa001c38088dd178d0c4e1d18def0742368c1898321050e0cac6138b3b034209bc10f8185040605a2195c2870de601346f5810796be0684137821f020e09aa190cc1b0d622d4a189c1bd0c2623ac0268c1a81ff008414d858d00420e8429c86b5091e00542ff828501fe1ca41b881030e422d72182c48f05090ad6010858d0bba1e7420e85391c0637043a982b518fa320c1e888b3182e013463c82870342087c16785e503fa19d464242cf9066320a15ac021055316342ee85390ea620bc64142a384da2452123c6cd193e326c0df82468537175415d429987a607da14acb4f091e172a148cc7d1906305c1e88db90cf22d3a13bc82d097909a6247827684cf177412bc851190509360238bc884930f4c421423b80021ca20e5c8f1073507060db813882eb177c2eb8ca2828706f409ac2870a2103ee0de851081bb011c085806d01ba038c48181fa817b03e443380fe816f046c33883c90f8217e2051c6e50ce501c600a836a805b08c409c82570552079a010c021005a02f401680a3004232740388c8f0ac200ec1244071816e32cc65480fb197a028c01085e700e2141c22985cb063e0a0c0db843281f7028c0108071016b179c05a868881470084051807101d715842f38507052a1a24053c0a70c69028e010802d16b2028c05ec54d0f75029e28088fe8147323c65480210a0e114c05b8cb306f2179c01683430e62368c3668067197a029c38140678a8e02f2010c02d0042028c2a6824d00cd028e0168021016e001c03381cf057a06a418f4067805a0084003800300e2172c25a8305052e09e403687fc804300840338c8f005a02dc038847308da207427f80a304d1019e010802d16b2330c0388c9d03d633041338cbd083e048440e840109fe14fc1dc80eb0a02019c2bd85b680cf0f24660843f0406046c65f402199862d64654802100ce02dc0978cbd016e32cc1bc8c9d005a01c418b8cc101f6114c054894f036e09b401d819281f732f40388317198218e40168013089a112c29e81a90146050c71181cb0eae1a1c07bc27b046e0b2a033c473005900866548b59198632740388c8f050e03dc65e806708aa3304229802081ef32a409a8c9d1986323c5ac80b719660de401680fb08a6118c1a187311b4623ac0db855101ed03ee0168135191e02dc64e8cc30bbe01c4226853f014603dc0db88eb1b460b3c1d040f78a8e392c13c864d0531028e291851b1119019e05b8cb316b20dec0518952805b00b465e807100ce179c2268453193a31fc05b8cb3062e11b46608ca904de16c4647856100761502016c07100ce1a2401685e7016b113423184e1000e37ac25a810b08b2140c1518174805b019c2f38071089a114c0168cbd16b2327463f8071062e11b46608ca904de1e5a016c06716b2179c038844d08a6019c2a98c9d0bce31fc03880b719660c5c0908cc1195209bc1bc850f005a323c0db84ea80cf02d4654833300ce01c404a406798fe327466180b519520ccc660826f016e32cc5ac8067197a071c36c837b0381019e5ac806703ae02d4654855718fe32741998cc104de01c423684ff0c360dc4081897d036e19ba05accc3193a019c63f8071016e32cc19c80f701f632f41bb8135198209bc2bb81b70b960a2c05a810b08c6186a07dc0f700ce10f40ec800905a2042c46e809681ef32746618c7f16b204d4660826f01ee0ebc65e40f798fe330c64e8135198209bc07b81b703063774167877281ef01c463f80b71966330c64e85df16b2019c09a8cc10aae0de413780f70476114c226853d08960a4419c80fb056e043c14cc39f0afd03ee00980fb0ece1eaa11dc26f0b2232fa07bc013036603fc0db81030cdd025608585cb08da016a033cc7f193a330c64780f7050e04d4660826f00e20a640db8039800e12d40858deb0b96))) (q (q (ReplayFast.packedGroup 6 0x151401082431936306c126c58d117d090e035800a83ef326c60d8c9f1942162c2b683d707422f1c6d5804709ce0b441bd8b5282a307dc236853d06aa05441e4823b893a1002116c3ed0f6907de090846d0761066623b817589361da2093c17508563292007c00f00be002a075c19b06ba114c39f80b3889e1d443e340799b561fda02fc49101d5003e02f800b001e32c4664801f0502008465d83770b1a14e44088e0f07a6139c5ea89271851003e02f800b004216340078c7b195a17741d18def003e329c009831500d61e3c11b822f045a30740db83491be225dc02387a4803f049c005400f8042163402f800b003e003c2ee807900260e8c6f785390ea61bf4059834b19360c4c2f28198816732dc40883d3073d01e629c87530dfa327c65a8cc507a202cc1a088b30bca10546118cc71b7209bc03c4127802e1f2c3c787db045e049c12c81bb89f616e200fc58d1902320c2ee85390dfa007c63e82f5102e0a445e1401f87a2177400f4199997209bc0dd878e801f002c02f8017091e26440074071993e32d42ef80b280bf017c005802100e232c4656879d1bde004c0eb822f046e1e3c0db834912ee0932038c07100be002c01081991976163466683d100d630a4459874d1b8219e45b0800903b21e3a0ccc0210b1a06641228e0f0dfa1d4c0fb83d1068222cc117806b087a22f20fbc22f00d610f461280a116b9066665b879d0d7e004c0eb822f00d61e3c11b843d183e0d245ab865d008e2f2a0a7c3f712e502861fe87f680e3002c00b805f004201c42c68cad048632bc3388e250f1e011c0db8bc907ae095a038c00b002e017c010858d048601c41e88e9d09f63894117878f008e08ec2dc81b70df61e342e089770b3e19c45e94071802e332c650826f1c4a1e3c02381b717a2060c1e987fe80bf002c0108c7b190e163402f8c8500e231f447786fd0ea6320c1e8867911662d3c42b8c1680e331ec0108c83190e177413b405f8042163464385e504cd002e15580a100e2017c2f38565191600840058c8d19260f440fb87311b561e8c0cc847707ee113422888ff0a3a1f4a005c5650015017e0508c9118ee322c010858d00e2179c64983d1028232542ec8671191209bc27b82fd04062f14023805f08a611342278489099e0cdc0a7405f9b66017c2fc42bb8a920bca050c0a10557236403842a98a020aaa05ac04d1b75028603880a10bce0cac64c40a1816a008403880a1055102ce1e8853904920d2c37e8753179e19e445980b316b50aa62f380210b1a183c6628a9b152e0c1415482bb196d095e1048365030102d60388257016a050415ac5d9056902d601082ed01690cae01d8702816b00842c68ca1083a37740a08ccb092209bc01980b516b9095e2f380210b1a31e42f08256860b178465042b58bc2328a154c811097e26544a383cb079e12541fd80d4816736e4611400b891a179c059838b089a148447f800b06d10a6e23785068463179c15d40a187a2162c2d640718462325c0388c9118ee0284010858d059e325431c8c89025a19c464940718462028464b802100e232342ee858d0a8a20ec236835506e20f243518dd908ee12e4200407180e20282118c0a100420a6c643858d194a17841188179199108c665285e1004216341188ccf04de0aa42568b60855306f43bf429b8552028414d830500420d9c2c6836b02ea0e846d1832b056a1af429c8753074236ac65a8c9f00761c8c3588c2286570a0c1438c9f19462d4c0df838f012a37ac30c837106550dae0ba836b0b1a0a1c1d08c9f047a326a1b5c1750b1a03ea1b3c593091e138c354432b8a121852182c0a105520b3c14dc0710bba151401083050b1a20ec1b8839916ae11b445f86a306aa0a6c59d4305837a20ec23683710f3a1ae46f780270d26060a181c6b7004d0aa62ee80210b1a02841548c8118f20a1c1678c850c721a6c1d0871108ee1b3434283c109fe138c1b8872b0add0b3e23581eb012611941b342a9804216340508c83046232142e88e0f08da20ec727896f06e20f2463e82f906be305c14dc4770f7a127c20042318bca048203cccc500f22f3a0e5c26f0779041e3d481ca814302846588c8b004231ec0838ca7191632c42ee858d18f63264143879d074203ec28886f30f522d540db8cad046200ec2a085e5195e09bc13586650c4200e2118c5dd1be2307408e82b909be00ec2968cae820f00842c68107195606fc15d848f0bfe17941b8838f195d041e2ee80210b1a326414380fb060a2d5207fc8dd1bd6042c4878230814300840508c8701fe041c65d429582f23292083cc87199a041c140c5e11949041e1e8858d083a14e46e087530cf222cc5b08c291b72041c5ea85e50412046c6674107849236e45ea40ff8042163464b80ff199232942f083a31bde3794137848f062e333a07fcc970042163431d85d50bca0e8c6678ca51bde09bc019830516c1028601080ff0b1a17740508c91074236ac0838c8d06ee204427383d318321ef45e241078bba16340838c92836319641354107883a370429c823b111e1c2c5a840a181fe00842c680a1020e323412286fd0ea6324c1e8867911662d4460c804d1b720c0c3778296820f31dc1418c93020e3222050c0ff0042163464983d10142323412286fd0ea619e44598b510d6230620b3cdb904922f12083c02107a2) (ReplayFast.packedGroup 6 0xdb41c684e8882739cc427400b8aba002a208c37706f22e921f6c0af00450f2e04c865e877717841e543ad8bc233821d3c051074d0cf62f3846d067a11321d3c4cd0bed0e3625482e4870b2d940fcc37903f10a3e14782ca86fb266c18ec21d061a0c74164436f86ee0d321adc7450eaa1ce41ad436986f20d361d08dab06be23a449d42d38216001c24880e9096a131c35241458922051407485b305a50cfe27a8450864311dc3c84303899a01240a48979026e128c1d9842084e709cc3fb42d5866611b408584191c12168c29e84ed06a90b3641d841f07220ab417886dd0916100215dc0130e6d036e06d82858b123392134cdeb16d9036e66f80db19c102e61bd80b884170dec0e1819d06b9036e1348cdd19c6036c105426999c6036c29c826911ee30b2134c0851c1e09a4084c05508da000c23a82ad0212131c19f85250b4612c42024269899a05bc1fb846d08220d8206dc3cb0bba33a415d8cdd19ca09a45eb80db0cf909a602486770bee118436e422d8dba118c240420b80aa071209fc5391c1e1bf409f40b981720d720d1c37b034507e60f2853883ef0f2408d41e7858a07e20ddc1f7001504a60a580f583ce0acc41040e19a0e340467082d516d500561e88bf28023004400a408181a232b2021c8c71105005e1e981aa802b10340dd822d002a020400b8547013a0fb42f2855506fa1aa4383820b06e2010c0708d568087123c0214081802a15541168d3f091e0df4354820b008703442628020802b0eb400a8357045a1fa4166822d1aea005c2ad8081013a09a41b88c0d1b36010c6cc40e197de3554021c5d107b222a200ac60f0ab6005c24780150d92010c1908003125617cc4bc40cf8b12302201cc0d10041005e00b80390376005a01cc385069a033c01c853f1b4e11fc2264039802a0dbc38383bb0c6500de0688d14802f08b401b8017091e0054209803901c2189a01cc40d1a2a156c1348d57091e02041b8868f19c2040c2598039050a35545c285d1037a0c0a01cc01506d200e41d3401781ea123c00b8080806f10ac01b80e1891e005420983690ab609a40408759098a082c1c6845d12b612cc4bc8043066a04a407040378f0a10aa00bc017006d10ae206830485fb09bc33882fc8847034459d441188ee112a1c3c1c706fe0e1a133c051060900e624782670b960c5c2118038868f17942378346832b17844324161832605840ca42bf8bb235fa118c21702a506ee16682bf037508b62ad82310ab609a41cd858d0ab6005424784130d520fdc2088627021e08b2208c3a90ab60054247841303761aa438384c50006082c1c6845d12f217cc021434984060d22203c2791c950fb62ad854087d7239c6d943cf8bb235721e5c5d919cd0ee633885a4873717841cd43b18bba336a1d7c5dd1a8d0eb62af8230806f123c01b439f90162fd21cdc5d90bba358a1c5c5d91abd0d462ef85db1a75025618b809480871a3c0214327864e0d42172c53b05c90db6235846485670acc299436b87ba0d52198c32506610da62f38586855b0f8428a4251855a09421b3c42f08750d962c686d28497092c3b643478a9619220ddc48f0bfe0d1c1b34037802a104c2ad85ff0f0a1e3c0a880370c4d005e00b8555045e1e3c3ed857b03750d1e24783470b2508b6105846904590d261e98770862714743ea430581a2003a179c23d17090bb62a88540840f06f408fc207023d0b3e6d18ddd0c2502b6382800d1c1e1adc3fb802507ee02b441f42ab8b9e087214bc47706e2048a14ac4911ad9048e09c81230b9500fe0db803e852323ac6ba42818caa315213bc0d1170902f614b80bc84e311dc3a6844d1b8220c20f3c1e71041052e192814b02a5099e24784b484af181c06f424d8b160e8a123c58b06d905de10481770ce501de0068076848737ac5c44077882201dc0ad4225853a2dba0f7cdeb16d1075e0e1871c82ff0de40f241679bd62d3209acdeb170d049e1bc81e50e090446088862681b303446a64071809a08d40fe400f80161564010800b00e20364093853f0a76003a093c58d02fe059c0fb40d980e2049c00f800b0a7e14ec01081ef003605fc06c858d052903660bf81bf01b232642c6813481b305fc06c858d02f105fe2f08860824f002c0eb81ef18fa321c0108071001614fc29d817f0bba16344a3824507420ff470786fd047a305c0938b4f1b722f0a0f7c55b0015003e2ae800e81b306fc6528c9b048e0ddc37a873107420d040c083ad01b101c6010800b003e14fc29d81ef0ab2156c29f8cc900e2162c662407180e233120fbc55d0ab632320f7c01b1955059e1bb853f0a7212fc707845309ce113423b87990aba2d440b38c1883af157463b417f803631ea093c3d3027d007e2a8800a801f006c645400b80162054005800f0042007c167812682a3004c117823703de1a74112850b12e5049e093858d02a1007e12181f7001e007c010817f197630a42f0858d0a8a22fa0bfc01f0bba093412181f7001e151400580210026075c090822f046e1e3c2f283490b1a06dc02382570ee60e843bb8ddd1b561d443918c2717663094104817e84af163465c8cb7179609bc33883d704e1093612181f7001e15140108c7d0b8e093460b41f7801e1f14005401f8016008412b801f10c201ac0fb425987d61c8a00fc01f04af2184005800f0f8a)) (q (ReplayFast.packedGroup 6 0x53e00881098bfa042209ec327083e0f7420286dd01c3103c30240db8016002406d813d01c2335c6838d0303ea053c68285e50a9204841b6414f850e177c1d180d11c06003c23681a100a2087c0fe803b040607dc1aa413d81b6002c2f081f50165036e0058ce103ea0cfa005c0110012002c06d813d19fe0e9c63e80d10022002c66f413d802233542ee8427050e33ec008858901a20e8463e8da3099a10840d0806f0792087c67e86751201036e005801101b6337c070c5e70655036e005801119ee16340048cd519d633fc2ee8cdf050e038406d8cfb19f209342a887771c0602fc36a81a119fa178c1dc40e180a204f206dc2870bba16340088511038607ba005c00b0bce156406d854100760a1206dc00b0bce036c381803b19b9036e00585590bce150401d800b01c201541d4801101b605041dd826881c3002c2f3832b001603840a08ce10bce0eec0e340e18022053c06d405b88c6168a005c0e100161624678400b81c2076400585891a19002e142805b00160a1c0fa805501a2088413184cd02de10844c683f707921fe40a883f509ca13b423b813b0e4e109430182c50c6e087c0db8505043a24020a8c1f50b120892005c01102a2088c0fa80d100160882111c5891a1108862c48c8283930344039800e82a3163406d40e180b607641b1853f0bca038466e8cf519e60a1c678867101a20e843bb8c7b1b461b5470b80510342087c0fe820104060ae42c240e186c6076402d827d01c2341c02a8deb03f22dc2070c05b04fa17ac38a87770daa0e846d186c11b5614e429e853f01c215941c288eb050e06dc0d0821f044608840a88055061a240434f80d1057207e40f2826b06e20dcc14f85810b0607242e786370e121c3410e872d0f260a8402b847b06b20574060808e82a317946818d0501a219c4007805103fa37ac1018b6b0b421fdc2e08150870b338402a82699bd60e12070c05b04fa14e437e83a11b46004406d80e100aa07e40e2826881c3340c0708d0101a2205c007856917b909f629c875307fa091c4598dd304e609f42608b6f0ad2320a1b1c05b06c6337406881c718f60d6c676436380b60d8c1cf85510a820da401d8ce102b22d921cfc36300b6004406d83ff073e153c02a83b10a810ffe1cf805501a2071404184cd19010ec63dc80d1038a32021cfc36f1a010d8e02d81c686b71ee4131854083b300241d881d90b1233620ecc00919a6076466b8055001207e46f58b6283b30ff40ec42d18b1a071a0ecccd119a633642f084bc829f33741ad8ce280b71784439400980120b441f18ce103b230b40a7835b19c61634117805a81d70ddc075405b887a339402d8b6486b70bd467241d980120b44616814f03b2338466e858d067f1dec1dd80b283b300241688cdd029e0d5c1b181d885a30f8c168431d8e721d1428942d180260b420fac58d0b12340a0ecc0550bfa08bc3cd831d01d9002e0b781f50841002600580090ba60c540ec87cb09690cb64bb8bee811b0ff404642d787b2046a168c32d05a109662ec8bf4833716346ab40b387fa1ddc1d087511b56096203cc3790fee066c139873f08a61754059407580f201d40b742d58bb2355a140c5891ac108b62c48b48838f0ff437887ee837716245d8400b8376002a0dac453055d01d61fb807480f30de41a083c9084101d603c87308093012433b8063845a17da02fc31705ae01ba02dc3fd06f21d7a00ac3fd0d9d002e00a83e3001500560da814f002a016c02f8c51066622ec626806f09720a0202fc2d500b7053c0da8c5707c6314402d88bb189a017c62c85d70d1a315202dc3e300b500560da814f07c60054199806307fa01d40e3837906ba1cec6e0857511c21fcc5f941c787fa0cfa03acb81062e01bc00984770972237403a8b2e80c72e1469f8317002611dc46e8bef0ede02bc39d86bb00c6355200ac3e3029e06d402d81c707fa0ffc1cf840b06b61ae41bc822f0aba0ff400987cf0cc206dc02380250b1a02bc00a874288170aec2c6805f0ea623bc6a3433f802623745f5833f1a850e7e1fe8d450aba08bc1bc835b00261f3c35c88dd036e0e7a1ffcb8b1702017c5c685d7097a2e220e3cb851a7e157411780130f9e23740db81c680b7004c46e805a85ab0ffc02a82d4836b004c0da42d58aba08bc3cd820105921c5c48b85b885a3034400541b581a206d400542bb87fa1b2a0a7c1bb029d06d602a82ba829f053c008886b18f905461fb840a829f00440da8c4f07c61fcc6a4815100a20b445c180ed0f3615745f68d4d043a0cfc34e814e82a32fb46a48c9b00be35442ee805b002e34f202dc0130fb6174c117855d00be0ccc23682d500b6054407886af1c5a393c271857b08150f8e02a801305750abe2da82af0c810cfe04688ed0cb906ee009832c836b06d4009819701a206ec196c0510cc1020e2f2833f01050aee11780ed0fb6174c196830c836b0aec0da436387c61084084406384120f6403141b58026157402a822f0ba606d41b1437f89660e920e3cbef0eb63552034c589038e0dfc29c83a3083a1bf46f786c500d1109e0088cde84fb0f4c1e88bde827b034463e406184fa109a011c45301ca038c09e810300c20cec011406587a60192190c321089d10662ee8d5086db0db42a043e98022107c1f4438d8bba17846ac436d8bca11ac226846b0a76) (ReplayFast.packedGroup 6 0x18f405b81f7013a154416b834981a20b9e2c6802085af245c00f83f7009603442c48b5c809701543f287f908a60f240b5845f0986012a0c8c0b7030e25a41cd82e7049a0e6c31e801107461afc70182d701a22d5c65d802111d61d8c0db8bcb0692064216bc055013a1b8c10180d1197232dc16b8bca85cf02dc12680b70c7a0e8c1d085391b5608a410782e701a200841ea8b5c841f1bcc7018055061a05fc15c820f050e23ac460826a85cf0de406882a189ce0082107c0d116c1061e2378931041e01bc15085e5030e0b9c49140678bce019a1acc5d91a9d0d3e2f384910c690cfe2ec8b8a84fb238413e412b88de09fc037831702560a82174c3f7003d086e10b8047126e237410d81fd05d20f2c193428584f20a1203dc58d00f50cd62c48d4286631dac0148484811b02340104327808e085c353865f090e07f216cc05105b10c4e2c68498856709e41598192860316246c742f380a2085416281fe85b308a40f742318b1a16246aa40e582d61814303840f085a039208ac323022a08c43fe418b85b20bcc16440979bd60144085879f0316063404b816905b207ea179c3010c590aa628d84fd055107be10081ef03f90886086815283db015419881ed06360c8c08682c9126e054a0f6c1ed031e0854185822105950b962c6841085ab08a416482cb042207ea166cba30f66362a036cdeb00a601b210dc325064609ec10d8812858f006c69f42a59776031463242a188de199a09fc3d1027d0a7e69e8c4d1702082c6a0429781a22d5214ac6d711d509f63468bbe83b70e846d185391c1e1fbc14b84e682c718f40ed8699059503e60b1800d01f108ee6378d9d048e3652110c2930c5906ae1fe8946833b08fc5d5417781a2329a0abc3f70ec1051e0ab8190803f08a42df401b803e006c06fc54d0139006e05a801f08da00440a38177103a10d400d83a50a4606741f8401b88da007c0a3881d086a05dc0ce81ab0a9a0fc427680df01de39bc081836708ee18f405b801b0baa14fc1b883c90022088411d427786ca03443a98d4d0ba2353a11dc77707421d446d586b506be09a413b8365047509de5dd8c65047a307a11dcb5707da2f2a110c37107920b0411485bb0af60644101822106be08962c6827c8443163439d86bb0042033c3b88276833b11b415685fd0b460b340ce4177803e11b40a3881d086a05dc236822482ef007c2a6881d0442122c0bb41ab89fe0f0421a81aa844b0fc42768e0883570f044c58400833b11b4008837f09fe0d4c1a7853d0956386a0bbc46d02ee13fc20083970db905de1c983dd069d007e00f802d816a002a00fc0b5033a0ea4008801f11b20ccc1cd846d032e00b40f481770b1a14f41d0844d1c3611dc4ab8663007608940d58d51170635346a58639037a19c447c41ab874236ac059835f18a60dec5a0419d816a007c1998011021223641cd8197005a0a542c483a1044600ec0bbc46d00220d541a98435074a148c28d810f094e0fc42da888c809f101402741438bc20b52090c5891b21007e05a8011021211b409085d50a8a1eec4368333028605dc2c5846d0022042472783c90242175441d8391083e067424582f109da06ac06f801f01de39ba0cec46d1c9e0f2409085d5047505de005846d0666151443687bb024217540088109028620ec1b88589074205dc6d586b51b4635246288b8506ba06f40ce41778b12002c2368e4f10da20ec1c8801102120f2409085d506e20e846d5829f08ee122c1af83e91736318c0bb8bfe853f0044084883b072211b472784e50802036c26483048287002c00882950b1a050c6a680b318a9050e005829f0b9a2e7c0a18d8e853f002c6398c7103962d2214acd551b2e2e9c0e58d9883bb08440ee819081eb103c216402d8f3e02d407a8deb0a3a0e4c30a802d0c310a1608680e284fb16246c140ab843e02aa134c0391a91093631e81f6847b0f5c0d542259a9e35746b1823d1715088e6a48d5905e6354a110c3e107ba10243614095832606441368203012907de114805104ca08040f7c21103d70b1c16540438672010a0f0c0110529076605c833482bf1784431414f8bc221e205cc06b001102de0f08406812b176405b400b801630dc2c48095186630b42f080b8812b002c61b8589001630dc04a833300de30bc61684b907a2057a04ac00b012a053c61940b9817214e20a7c00b187230dc2e880b980aa002c0088c31029e076204ac00b1872176461b86710ba21a04707871b00160044618858d186e025461783d10f6e06ac59e8073182d02560058c2d002230c43bb86d507421b346d18c3708da07ac61a80951c36006c22684b90a7611dc334835f06c21a141b883f70b6e0a941a74095801611b40048011186230ac29f853d0bce02e41a98c3b167a0dc43518477012907ae005846d001230ac0088c31024220ec2a88e4f0bce0dc41e48c3b06ba167c14383f70b82068410f85ba83b337ac0058c2f02fe2cf20a5c519062503fe162875c81eb001c0048deb021603fc028814b073203d207fc00701fd05461fe8dd281b711c41ca82f08017002c199801101b6042400540db8016236406d801119ee33f40048cd5001633fc67d879d1c06337c14380d1034231f410f846d00a207f434f8203055e0bac5ed40938bca152423580930a820dac15682e50c9e07aa06dc0db0016)))) (q (q (q (ReplayFast.packedGroup 6 0x1406e801f003601ea00fc6b100360e8c701801f028e021c0db88eb18c1007e358801b028e021c0ed81b70521001600e8011014e02342a58547003e0e2c1e783590736001412c8db9029e0bd40248142800b0ddc1cd85370a7a19f423b84510972373c0a1800504c60b4a00fc08d014e0074008801f1a9a00bc10b80470ffa02a40458d4909b2326a017c08d014e004400f8d4d0b1217ac375854b1a9e151c6a587771c2e1b542e886fd0ce22b5c569853d02f62fb406283d90682114c08d859f089e08142b3856b097217d40b9825d0a21007e00e80bd003a1ac404685470a7a029c00f823101ea14e40e386fd17de355440b8d52803f0074046805504c600bc054805b031a0454072830b0986007a07acc5118aa04fc629408d813a023206ec1590039029e00e80a7017b085c02388dd0ffa022c19886e28153098c01786e2814f00ec046401f8a7616a400f402f8cf6015413d8215031e07fc017866a812f151c29e86b10022042c00380971bd60c7c33d805101ba077c043830901790236046801c80b7045c02d40658c7a0192046c63d02c61ac40cb810b000e01cc0a3830902a6078c12881fb05f605a2043cdeb01d2124404381310969016e291805a80cb01bc4918064810f03a4283849103aa23fa032c46f04fe119a025cd4317d60bac1018264803b02d4025854b0a7a006c0cb801d00ca029c0468086814f09e419185470462086c054408d80ca007413c83230022006c02585470a9605ec0cb821b014e0884131808d07360e2c0a188c90b590236008808d0a7235341068d488153098c110401d8096151c2a5853d0a76006c0cb8065011602a404381970036012c29d853d0a96151c032808b0152086c008817b003a029a054c21b046201540b6845f066e0fd42d4851d086e16ec2db82290f9209ec0f640a790462e046a28d43106a0b0c0e180af0c7e174200ec08b00ca065c02585470436152c29e853b0022006c00e8d4b1a9e2e0c6a68bed0ba21adc0eb401d8436004400e8121079e0e2c17a8142803b015407a839b02da07b4248865104f6062c00e863081170bcc16c4087989a00445a08c4f029e0da2032c03b00970194119808b014e08c427c80a7013a01940c3808b0c7a004400d8055066a1aac371821106160b2c063822912d207dc1868281025e192c38782ff010e083c1fb804b1a9e18e46a540a7830e022c008801b014e2d046268c4f029e14e404e86fd176e110c62a40a7830e022c008801b0152029c0958d3d1702351469f8d4107fa17640d1412b80ca061c045801102560ad41e7838b02860bd41e882768257006c032808b0022027409040a7815201940c3808b0c7a004400d81dd0596029c69e8d451a7e32641fe85d90d9d029e0458065030e027400d80110242029c1cd4121811a09a464d84d91a99023629c86fd011a0ff45c28d5508862fba046c08d103e09cc25e862a8153065c0328187011618f4008801b00aa0274371821106160b2c48880a902c206ac1cd83a307421ae47018dab053e03d46a58b8303ae2fb207ac539038a05fc5c340a98c7a019402a86e3042208b416540658116004400d83270256093405b827910be0a140c9820308a6118c0db80f512d20e6c03283350d560c4c2c6819b01520482032c01b07460e8429c841d0d72380c6d582230dfa0a7c1a1806505862fc2046cd3f1a9209cc5c2408b811608cc046808b0322006c472408d8116082c0c8801b00f6006c0088177013a178400d85390ea60344656808d1791029e2a985e70922141c0748293014d082e31e808b00aa1b8c00d81910022178411d8177041603442c48cac84170e8c1d086b91c0636ac0688cab04162d5211dc63d04220b2c02a822d861607de488867b00aa15441148541003e0c34201840f05fe0674224844501de095c0b5419d81fa043c22f84e505e1022e0c880110036178412680b704f20a140c98463036e03d403d83a10a22379c14389691ada2e64630808b1af106460cb8191068e06740a781f7046606440ce8197068e053c11682c103ee004419785390dfa07dc34b809d04fa00e2116c191032e06741a3814f03ee18f40088055013a1b8c108830b047608b42d7804b04520fdc107c525041e23ca11dc53906c60cba0fbc011064e0934142845308c603d416082a50d2e24ea0cec19d03ee08ce40682b283ef06740fb834903ee02740ce863d00aa1b8c108830b05960d9c02a822905ae14fc257816d0986117c36e85a9041f10dc2de41f7833a064400881f70bc20e8c35c809d01a232d45ab81d7179507de0c8819d002207dc2f083a11b56034420a82a083ef06440cb8161033a0d1c31e80550dc60c2c10882cb122206ac1cd83a30a7208cc10741ab8922141c177862e833b064431e8011033a07dc13c82850326114c23181b701ea0894172896906860a54189419d832e00440c88347033a093413c82850326114c0db89690736144414382cc833b065c0c88347049a09e4142819308a6118c0db80f512d20e6c29c85110ea60a1c11d81ab033903d60b780f50841064631e8011016e061c0ee82cb0322053c126836b013a0b042d780b7122e08b4025855105d10dae008832f003614e437e83630ec6034445e802111c22eca1b1c05502fe108a0c8c0b70c7a0774165819103ee0d8c1b3c01101a20d962c48cb686c7) (ReplayFast.packedGroup 6 0x10746ee83a11b46184c5a080070236082414e8bb6807f008c002800b00aa10746ee83a11b46184c5a0808b0232030c22f400981a2130401f80090062013c0a786ed00363132027c0d109820ccc62680bd0dd900fe0688005030e00c40a7873d047a2eda003c007000a31240098003007e0144613403f81a2315a003c0070012006c6244007800e004463340078046053c1ab8c5f000e00146248013007e013c0e782bd18da000c0d483771276114c2268483073a03c41f981f30359013e0118c75048a383c0a78a7114da2d2c1bc82730ede24ec73a84f3083611e426b845a807f04040a2400798be315c01180091892002c00382071695001e011804f18d6002462485390dfa002c003879f17820a64470824918da047c01d83710a7e179c01f404f804601540fc84d4806330f42cb807507ee008c02780530062312c2ee8011188214e4035800b02b22cfc0bf80a5187e02346224075809e05bc2cb406b8cb6013c1ad8023009e098c26687b90062312c2ee8c47083a1b1c3c385e5084230f46248131079209bc338811b0b3e0124096847d041217042298637188a2ed4225857d094e0eca027c5c5183201d40358c3f009e312407f8c4701be002c61e826f036a012203ac06b187e013c62485c51832310c5da8c4705d6080c104805103fe07f4095800a80d7008c02785c51832310c0088c410062312c2ee85390dfa01ac5da83d311c220441a2837106f231142298b3f1bd604e40f1812480d700446208031189617742e28c19188615a459f87b7188d013e01185c51832310c0088c410062312c2ee85e5009e0c5c61e84770712092459f85691769013e1998c3e8063013c61f80310016019c0354031804601d42a9804f187e311c0bd85e70a82050462485d90ce200c45da85ab0c8501d60278c3f00d701ac2f08c3c80d731140088c410bce0192027c023066631242ec85e70022310462386710f7614ec2a285390eee383c70b804f08da386c621844d097211dc6f18669176a1a1419e835f07ee0dc41f3824e80cb008c1b74027802608ac11b82cb0516157411b81cd0365009603284830809008e0128023081a0f8c083806b022a02a400c807700ea0424013407b80aa08bc3cd80ed061a245c164406b80d60f8c011406b804a03440884027804a162469240258b1201ec054802300aa0094382806b02fe009a03dc07b0152008c02a80250e0a01ac0bf80850142024c04040a1803635ea042c07b0152009413783bd007603444b48ccc80f702a40118055004a1c14035817f1c1e0e9c0b784cd07ee020c1b0847700ca0cd46be81cb1af501ae008802500460154054858900d60d941d384cd060235340418417077901ae008858901b1009e00d8334804b001401180a9003201dc0054023804600441124023804e0284011807b0172153411b80cc8047009c050802300d60b02011c339004e02a405080b90e7a0fbc117831511b6006404280c70046162c06783d9015e02b41fb81a68047009c0548379014202e439e822f0aba163406780af015a0fdc18880230e76040c0db81d1004a364435b878302ad040e117871e804702e4117855d01521acc35d8dc1004a0d0c0db8023035e09e413d830705b20b52056c0a9015e08bc2ae83790fee1cec35987e1004902862c685891a69009e0548005003607d403d81bd06f202b41608105001e01443828e0f0d6e1bf40508025004e1b9c057810308a616d406740ad81520de400281f5037a0134056410581a208c2054c0a9046202a409d858d0b1234d40028305015216342c48104829b1bdc18e413b817202a42ae822f124a163c02882e701a21aaa076c0b901da08bc10083830aba10c418841158b12324a088c5891a31041e2c48d2e8153022c0548055020e37ac2c48b7c820f015405c855d01da08bc1868383022a245c185828d0d05030e0038483022102a60028589081a01540b0816500aa030c054800b101e022c29b8deb02c62d745d683a702de098c26687b9084206ec201808312f20a1c1788baf029a1394137813b08ee0ae4083871304d50596068816380aa37ac35541619bd62e7a054c01b00aa1624054415786ba055c2b840c380e2013411a869f11ee058c3c08253043a030c0b0416391ee058408e804d046a1a7c164816505f618620b0c58d0851045602a8431022904a6358800702161e7c09441538aa609020a3c0d11a3104fe0688d12827b325408d8c928263103c02984cb078d04ae0f8843f04961df2090c0d11919045e6f58b82822b24042de8255041d00c60188c3e80c709bc1998d36809f01542f387bb1c360424031853b055214ac02740f596fa36dc62340e5866622fc62440e19bd62dd206ec2ab0b7502f614d8194815706f41bc82a3006502a66f58b94814f0a0c055409d8bba0afa04bc54305d900ae2ee8b8c802b02742a38217077e00ac19180bb002900ae39b8937042e02ec16e818f00563852046c8f70a8e04f2045c4c701c10196266840080b714f404e404b87360e9c15a40498bb2074a017c5d50642114200fce730885005619282db102500160c3801b000a005400ec5e10bb2351200ac005003a004400d80151a7a006c0088deb00a205da00ac01b002a00740cb8096802b027400d8005003e007406e8d3f0b1a1ac431e8065189a35140258051002a326200fc09d003a)) (q (ReplayFast.packedGroup 6 0x27c01880710406000c00f802907a2010c2ec8035062e0664071402986f200bc25c80850681005604f8031009a36dc00a85e116e5005604f8031009a36dc00a8b7b0006007c1a580f4802b027c018804d1b6e154405f8035002a2d8c01485db16e500562a880bf006a027c018804d1b6e047403882db0006007c05b82d9002a06945a840298aa202fc04f8031009a36dc038820302f61d3c01440858e661d4404240438006007c1e88043042e336204fc003003e027c02f803502360b442ed8d1882370ff42ea8949023e130464980450085038e2ea815f0bb21ab438140d78baa036c1388788813f0ff41e88247097a1e243a685d508ee37041f5401587a2010c6dc8b7c80070f8c02a8011002a000c0ac80d7099a038c04f80350bca0c5c04b847711c6046c2f080d100722d4208dcbe11a3219f468b409f8bb2014c04f88e281c7035c26683e3002204b206bc0d700aa0f1400a8003131a0fd4272847707c617dc0af860507ee00440298e0f06c204b206bc055078a0054001898d07ea13942768749026d027e04f80d1191a05fc5a8409f97c23464689867f16e5005614e80148137015404583b308bd005602288dd0132084c10c809f0a4a026c08d80150bce124428380d701c603f4488828e81c705ac263895d11f900561f1809f02d6131c02a8015008a117c33b816d08c6120c08785e501c6186c0ec831b1236067208dc15b013f0f8c04c83e507be0f241018055008a027c2f280350236051c09e409f82da1b742784099808a237402a81fd0132121437140998132121c04f407f84de00a2012c131004900f601e81808007000c156847508da17f426385a30962101403f83c281cb0f4c0724015808a0052063c0c703dd04fe0028492827717841d741338bc20cfa063c051018d009e01380b8824b004418f40e78282353a06fc8c71a49031e10a81e6802b015400a82170dc5016602880351a2614f400f83d300ae0ce469783ef05be008c3388cd503ba016410a80b705b1016602b807100b231045bb80c7015e200a044c0450259018e0088cd480b706f4077404586061ef40228deb00b6118c234846d029201140a582f100c6085c02d804508da05240a5846f08c611a417880631cce037c3228e27056201140a482a7011203cc18d826d0016080c0c28ddd1bde049422380e70e31049648c80a10c5e0e6a073c13302761142044c089026d037e08680e70e5e0b6c10981ea80c7197c21c86a680b7399c02d87bd00c6049202dc149042e385402d86a701be149c3df413b8baa024a058c671016104b609f8c8c824b011415786410b6a042c170402380460bf208fc02302a1045601184128223008c0ed405f8046017a059c023016503ae01180ea80f3008c03c410980461fba083c0230345041601187b28207008c1a6410180461af207fc0230c15031601180c481f7008c49d40f180460922077c023023d03b601180fa8147008c05140e5804616b206dc02311650366011812c819f008c45840cd80461c02061c02302f102f6011838e8163008c27b40ad80461662054c0230da1029601182f88143008c1d14095804617aa049c023083902360118776810b008c1da407d80460eda035c0230cd901a60118668806b008c01a801f016a00c468d80111a620ff4068803b192a25a402883511bd62dfc07280371a4d00d602a80351bd62dfa01ac023002234c402a8d1b0bc200d40fc8d26806f008c13940358bfa32540688d1a803f007c01a8d20803f004400f8d2a8043382407182e30d15007e68a80d1003e01cc010402980461ba200fc03708a6007c68a80d10042399c2da80ef062e00a469b4037806e3452031c31701de16d201bc02316f2178411f401f97ce00dc69c8b79003e179401c85df1a2900e60118368803f008c5bc8d370bae007c69a4037853634dc01185e7006d00a60148d34806f2de468a85db06d100d601a8d348053008c2ec80351a4214e437e8085007234cc031806b08a6335c1a0806916f2232c01180351a4214e437e8341079200dc0108e67029201142da802900f900e601180850bb200d469080391275021601a8d21002234ac1bc837716f234cc01c804904da225466b84411a2900e601a8d21002234ac229803906f20cec5bc811b0406016466b82090f3e2f9a01cc0230bb200d469085390dfa00e446583408073008c2ec80351a420e8c6f785390dfa00e466b8341079200dc010864109421a9a01cc5471a2a00e402b80450ef101ae01180351a4217642f586eb0a721bf41d08dab0ce200446958d3306ee205c5f3806308a601ac23e8d390bce1a44226406b804617641d086cd04da17bc2e1857280c7008c2ec80351a42004469584bf1a6500d601180111a56021401b80210f7634e42ee8063066634dc47785eb1c1e1bac03581b71cfa11b440e835307920dc421a803502360d7c1c7820308ee34cc32f84c50162036a031c02319ae00dc01085dd074637bc68a8063030a11b41998203041201440ff8be7058a0aba042c03b1a29020601187c280f7008c28840778046379a03ac02307b501ae2a6809480a7008c29c404f804639d201fc0230741002606880090232314401f807b006100fe0048c51000a002c02a803f0bca024c04b8c4d101e314a01fc00918a2053c02783c9007d013e0118005001600246288055029e) (ReplayFast.packedGroup 6 0xec0688055024e014c0f2837101421bcc01f87a902a615442c185810c6e0adc065804116be2d8413780d9050e06c430e403d807e36ac0b78421099a0fdc1e483610c4602a201ac02f00020344025402f8002015404184cd0bca004c001880f024e015404b80d11bd62d6a011c00100aa008c04184cd098e004c18b84770bc200fc6d5836107ee14941ef83b309561294030851e8047000402a80130006049c011879f0265008e000802300fe080c01a4023808a000400180550026049c3cf80d116bd0006001800500b200040318143004601740178d930fba01fa011c059007a000c0318143007e368c0008013009e0dc41bc802300ca141c248845302462e9c2208ba8804700fc6d18003000a23ac0db8023005f0344017402386f20dc409c80571752008c59a40659b3636645d580230f3e3032027c03d0006018c0a1803f1b5600040098103010203ec027835d0bce13cc24a841b09ae01941438b15162e0352032c03d0006018c0a180fb08a6004c0408477089600fc6d5835d07ee040c2f3853f000a01d410f85bf0512140410081fb0d06011c18c80dc80c7179404b801300b2000401e85e500c6000c2f0803902062e941b88065038201ea032c001000617846c8803d050e3654283879f08a6031460340638006019418e8def1c0637941308578807b0004001805900c600f41998d6f0bc20404143829b1ae9018e187803d80b2000400181430036018a000c00300b2355400980010baa050c1c68333028234fc6a98027037e0c740238def0659000600182c700b2355400085e51aae00345f780470f3e00545c2400180b235540508def0d7e004c01c8103170a0dc40338001008e2fbc10483d90079019e00980391bd62e12031c003000a03440078051002a37ac5c8405d8186000a02cc0030036000c0028ced0026000c002800b009a338468180591a0a179402e80391b6e2daa02ec003000a0eb202cc0050016176c6db87bd16d619fc5ee405782722e9a024c01b0005010e00282668027004c0088d490006001413380130022010c6f58b9a808700440098d490006001402d8cf6802b00540014037802237ac5c7402580b6000a009c01302de10842018025008a0154266842107ea1394276813701e619ea018cb8f1666008c5d04013802600c401ac79f013100c6480821f0006001447b800b00aa00440188d4d17da082401a4031877e0ae4480821f11ee015401880359bd600da018c003000a002c2f08003002201dc0be85fb007603444b48cba802723dc1018031061a087c01a8013017601b401bc003000a002c46280370bc200fc0508da31bde068412f8184806f000c0088d4d1706352c5f68019014500d604588f700620c3447a821f0406000c002800b0022026c10c8229053a120c08980fd0506068437f8da31bba00d43e68b82806b178401f403180060014045805505b60b241be891105fe026c33b8483033900be022800e80530ff43a2875501421a5403e85d502a9009e0a68002803f2fc43cf8b86803310642ec80e6802b024c167803e80270154001800506fa1b8a006c0931bba08241ec80c5030a17c405640038006003400a818900320c6410a863d102a000c0098003001a236c117853103f624243d3851d1c8900660138002802b000c00688db04f203da006c0b900070044006801500ae00641998035001a0044689803b01a23234039846d016a2ddc1aa8031015e0f24001806304de34bc10480b080070064236835506a610d405a8073019239bc0288333006a0034008800305e60a1419482751a5e262c063830b0ce22024095805c803300440068d13024201446f5800d0022347c00c8be51a2600a401a85db003e114c0178b76803f000c30b801e805f00bc25c8011001a344c01480350bb6347c001801f00322f941e9844f022a0164696402f802200346898029006a176c68f801917ca000c370801e805300440068d1f00322f94001801f0bca17840784019801a0044044401581122f92006c0150052003401a8037003200c403880491a49006600c8029005e0054001801f07fa010c0838d228093000c00f8203042e0bac5f140438006007c1fe8037001a00d4014801500ce1d8c69485d701be252201bc00d006a00a400a8003003e334c01b8d290bae010c018811f021212e423b8d11089609bc22980491a49010e00680350052005401b8d290bae02846f78cd300e2080c3d68d10806f00a400a85e70e0600ec6884019801a00d40148015006d0036014802f003200540088003003e003429d85430a963494691812f19a607a432b837b0086080c0c082390dea0fdc1fe86cd006215c411a87608087000c00f8071115e00c427380a50e76166c44d400d8bca00a40178019002a00444b482ed0a8234a4691812f030e334c0f4865700d6080c1bd80031a4a010c023800d0b3607f42d388d680d70dec0c081750dea377436680930c2215ca006c37b0006007c05288cf006201c40068ea88087007c1f788c7119d00a6001801f016a00a2017c003003e02d40178029866600a401a40378bb63442017c0b50062000c00f801500be00d42ec811f0982322c02880e0805300c42ec80b2802b000c00f809f0062047403882b9040600541bc8029011a028401b8039009e03ec70b8def075617940218185006a17c40354029802a))) (q (q (ReplayFast.packedGroup 5 0x24c6ee80110032179c168802b001600840c1402b80020ea404340218006006c05a813e803300041d4800b0bb609bc00c80110006006c0498ddd000a034400780511bd600cc5cc40198126377404a871500060014143818500ea03441358203043e003c15c825a8023176c005807f0406000c0498ddd04de00cc00680010752008c02986fd06ea00140fe81ff01a200ec10f82b9001e17ec16289690006003401f8da3043e06841418045000200440b38227021a03e2008c0530ea600fc3608dab07fa047c34a84e701b6024406684ef06e6134c0b88a4701a90036001801b001a000c00585e101263774010826f0066004400680030016006400083a9000a008c6f580d1001e01140188b9e8047010c00140218022003400180190bc200041d480051ad600845d0879f1bd630140288017001d0086006800300b6002a00cc00d0006002c02d846f0032008400885071bd62e8a010c00d000600041d480428033006403784b90bca003400080110bbe03c4010800d0bbe024c6ee803f1b4617940058003002237ac04b87d11739008602386ed18050066037831708de0034001800b002207842f0828701da2e3c01b879f02160082006c00d0022352c001800b0002006c69e80190bca11bc2838419012603c45f6879f070e2e0a00cc0030036002c008800d1a9606fc00281971a9e176400c8d51017a0b0c0398128803300340088003003634f46a580010752141c0438453020a2e0a009c7530dfa20cc000400d801a000c0058001075200140088419009234f40098bed002e003c0288015022d004e023879f002a2e0a006c0110aa600341418d4d01d20d3c25c86850282353c2ec8671012a1c6c034400d80220064005800301da00041d48011010e2e0a005c003000a00b2000c003000a000400688f700150036001801b0056008c00080550006028400680130dee3502009c00d000200ac02a8023002a000c009880f0269003601580230002015400a800d006a2e02006c0010aa202fc0158055004600540298003002600140f28371048600d45c5800d165e026c2418463021e12dc323861a8057000402a8003002600ac1d3802f0036007409381331b6e0b4a017c29b0057008c00080550006004c017812702b200aa017c003005e006c04e402f866604ea011c5e10046000402a802f0666020c266803500aa005414b402f8006006c011800100aa00bc01a80a1002a37bc5988b9704de06141048b94806b0564000402f80aa00543cf8045052d008e00088f7005e004c001800100aa203c0938005032e00d401e80d1004604a45ad40238006004c0008023005e00d401e80ef036e) (ReplayFast.packedGroup 4 0x3405a80150012003c0288011000e1794199800b189a009c04b8c52802b0044006800107fa005c00a82d1097a17940598d44802b005c00a80110006006400d8d448033003402f8000802f1784006800b000200a426e83fd0006009401f811f0212228425e8dab09de0f5c1e684e7092e0344077805d03720e043a3874b0f261a84060808f01220bdc0ae4015801a00041e880d68023000c00280010752006400780110016003400a8047009a007402980930ea6377400d802d015600840888017176d0056015801d0016000c0028001075200640078011001a37ac0298753057600545a0402d8006001400083a90032003c008800d0576313200ec00100060ea42f4800d0736053c04383fd003604cc03c801c805700442f4800100560e6c28380e911b21ef422984b9003a03fc12c402b8002000c00283a90032003c008800b003637ac3de801500432e0400b8b2e8033011400c80110bd20004010839b01ca0962010c0511bd60114005801902320044006800100a61bf43a98375002a28345088b2f019a033c06983fb07f212ec28b401980a2004400585e90006006c0228019013a37ac5f58b810146350a00cc0030036004400680010bce00ac00c803f05a236ac6d18c4d004201dc053819e803317a400e40118016003400085db04de)) (q (ReplayFast.packedGroup 3 0x40038011001a017c6a2400b8002003400383fd0012004403c800b05a203ac06b86ad07a60bb400f400b801200442f28d5e800f002405a8c55016a004400385e506660024001800d00020ea42f0801300161ab400a8023020600e401f8da302ce23ac0db82ed024a1a5a00ac00b016a004400385e50666025c62d400b8bc2017400540138bc2002c02e800b016a00440038141004a00041d48b47004637aa004c0b50022005400385e5002e002419581948013005c001800500020ea400680b5002a002400780510022001c199800b004a004c6f58b42802702d400a80530022001c2f28012802f000c00280010752) (q (ReplayFast.packedGroup 1 0x12400480111af6000c0028001001a004400383fd0016004c1d4807901a2178400780cd008a2ce2009c00b000600041d480050391002e001801b0016) (ReplayFast.packedGroup 0 0x34000800700be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30664 : (runProg 6 (evenMask 217) (s30664,get4 s30664 0) p30664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h61 h66 h74 h75 h85 h89 h105 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30664 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4871,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5942,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z2004,Z7003,Z2004,Z2004⟩,Z2992⟩,⟨⟨(R Z298 u66 66),Z5260,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1355 u89 89),(R Z6308 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 Z2218 105),Z7405,(R u105 Z2218 105),(R u105 Z2218 105)⟩,(R Z3207 u125 125)⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5455,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1602 96),(R Z6584 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),Z7540,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3500⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5745,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1844,(R Z6829 u89 89),Z1844,Z1844⟩,⟨Z2677,Z7770,Z2677,Z2677⟩,Z3794⟩⟩,⟨⟨⟨Z161,Z5003,Z161,Z161⟩,⟨Z1154,Z6008,Z1154,Z1154⟩,⟨(R u48 Z2041 48),Z7074,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3025 u51 51)⟩,⟨⟨Z346,Z5307,Z346,Z346⟩,⟨(R u32 Z1426 32),Z6340,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R (R Z7439 u89 89) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3320⟩,⟨⟨Z628,Z5547,Z628,Z628⟩,⟨(R u96 Z1647 96),Z6668,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),Z7589,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3572⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5779,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1867,Z6853,Z1867,Z1867⟩,(R Z2756 u50 50),Z3845⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5104,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1216 32),Z6080,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2079,Z7098,Z2079,Z2079⟩,Z3077⟩,⟨⟨Z379,Z5363,Z379,Z379⟩,⟨(R u61 Z1482 61),Z6418,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u61 Z2315 61),Z7465,(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3384⟩,⟨⟨(R Z693 u10 10),Z5660,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6737 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7691 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3647⟩,⟨⟨Z997,Z5813,Z997,Z997⟩,⟨(R (R Z1918 u97 97) u117 117),Z6898,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2840,Z3866⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5183,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1258,Z6140,Z1258,Z1258⟩,⟨(R u105 Z2165 105),Z7135,(R u105 Z2165 105),(R u105 Z2165 105)⟩,(R u61 Z3117 61)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5389,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1556 96),(R (R Z6514 u89 89) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R Z7514 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨(R Z749 u11 11),Z5705,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6791,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2616 113),(R (R Z7725 u89 89) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3710⟩,⟨⟨Z1030,Z5862,Z1030,Z1030⟩,⟨Z1955,(R Z6960 u89 89),Z1955,Z1955⟩,(R u61 (R u49 Z2911 49) 61),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4896,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5978,Z1114,Z1114⟩,⟨Z2010,(R Z7011 u118 118),Z2010,Z2010⟩,Z2996⟩,⟨⟨Z309,Z5266,Z309,Z309⟩,⟨(R Z1383 u11 11),Z6316,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u105 Z2227 105),(R Z7412 u89 89),(R u105 Z2227 105),(R u105 Z2227 105)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z591 u10 10),Z5477,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1606 96),Z6605,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z7552 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3508⟩,⟨⟨Z922,Z5749,Z922,Z922⟩,⟨Z1848,(R (R Z6834 u89 89) u118 118),Z1848,Z1848⟩,⟨(R u61 (R u49 Z2686 49) 61),(R Z7782 u118 118),(R u61 (R u49 Z2686 49) 61),(R u61 (R u49 Z2686 49) 61)⟩,Z3813⟩⟩,⟨⟨⟨Z172,Z5024,Z172,Z172⟩,⟨(R u119 (R u85 Z1178 85) 119),Z6024,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2048 48),Z7080,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3044⟩,⟨⟨Z351,Z5311,Z351,Z351⟩,⟨(R u96 Z1444 96),Z6366,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z7445,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3331⟩,⟨⟨Z648,Z5581,Z648,Z648⟩,⟨(R u96 Z1651 96),Z6704,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),Z7595,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3618⟩,⟨⟨Z979,Z5787,Z979,Z979⟩,⟨Z1871,Z6860,Z1871,Z1871⟩,(R u119 Z2821 119),Z3852⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5143,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1229 96),Z6096,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 Z2121 105),Z7104,(R u105 Z2121 105),(R u105 Z2121 105)⟩,Z3099⟩,⟨⟨Z401,Z5370,Z401,Z401⟩,⟨(R (R Z1515 u89 89) u125 125),Z6438,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u105 Z2334 105),Z7477,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3392⟩,⟨⟨(R u74 Z702 74),Z5669,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1750,(R Z6743 u118 118),Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R Z7697 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩,⟨⟨Z1015,Z5828,Z1015,Z1015⟩,⟨Z1924,Z6936,Z1924,Z1924⟩,(R Z2865 u55 55),Z3874⟩⟩,⟨⟨⟨Z276,Z5187,Z276,Z276⟩,⟨(R u9 Z1270 9),(R Z6150 u118 118),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u105 (R u74 Z2169 74) 105),(R Z7147 u118 118),(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,(R u61 Z3126 61)⟩,⟨⟨(R u75 Z544 75),Z5405,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1560 96),Z6534,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R Z7520 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3455⟩,⟨⟨Z777,Z5714,Z777,Z777⟩,⟨(R Z1812 u97 97),Z6797,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2646,(R Z7736 u118 118),Z2646,Z2646⟩,Z3759⟩,⟨⟨Z1038,Z5866,Z1038,Z1038⟩,⟨Z1968,(R Z6966 u118 118),Z1968,Z1968⟩,Z2946,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4910,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1122 85),(R Z5987 u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u119 Z2019 119),(R Z7028 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3002⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5280,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u75 Z1403 75),Z6320,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z7417,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z600 75),Z5483,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1629 32),(R Z6612 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7578 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3528⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5760,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1856,Z6840,Z1856,Z1856⟩,⟨Z2742,(R Z7803 u118 118),Z2742,Z2742⟩,Z3826⟩⟩,⟨⟨⟨Z177,Z5055,Z177,Z177⟩,⟨(R u85 Z1188 85),Z6046,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2064 112),Z7086,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3049⟩,⟨⟨Z356,Z5325,Z356,Z356⟩,⟨(R u96 Z1452 96),(R Z6384 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z7451,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339⟩,⟨⟨Z659,Z5597,Z659,Z659⟩,⟨(R u96 Z1655 96),Z6721,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),Z7602,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3633⟩,⟨⟨(R Z985 u81 81),Z5803,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6876 u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u119 Z2831 119),Z3857⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5147,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u96 Z1238 96),Z6116,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),(R Z7120 u89 89),(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,Z3104⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5374,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1532 32),(R Z6496 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,(R Z7490 u89 89),Z2348,Z2348⟩,Z3397⟩,⟨⟨(R u74 Z715 74),Z5684,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6780,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7703 u89 89),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3665⟩,⟨⟨Z1019,Z5837,Z1019,Z1019⟩,⟨Z1930,(R Z6941 u118 118),Z1930,Z1930⟩,(R u119 Z2876 119),Z3885⟩⟩,⟨⟨⟨Z283,Z5198,Z283,Z283⟩,⟨(R Z1328 u10 10),Z6159,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2177 74),(R Z7164 u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u61 Z3163 61)⟩,⟨⟨(R u75 Z548 75),Z5411,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1577 32),Z6546,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R Z7526 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5723,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z6804,Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7743 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3764⟩,⟨⟨(R u85 Z1070 85),Z5870,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1974 u118 118),(R Z6986 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2965,Z4848⟩⟩⟩,⟨⟨⟨⟨Z141,Z4935,Z141,Z141⟩,⟨(R u85 Z1129 85),Z5996,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2025,Z7069,Z2025,Z2025⟩,Z3018⟩,⟨⟨Z332,Z5303,Z332,Z332⟩,⟨(R u32 Z1414 32),(R Z6330 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),(R Z7434 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z618,Z5508,Z618,Z618⟩,⟨(R u96 Z1643 96),Z6624,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R (R Z7583 u89 89) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3561⟩,⟨⟨Z941,Z5773,Z941,Z941⟩,⟨Z1860,Z6846,Z1860,Z1860⟩,⟨Z2749,(R Z7810 u118 118),Z2749,Z2749⟩,Z3830⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5071,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u119 Z1193 119),Z6062,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2071 112),Z7092,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3054⟩,⟨⟨Z372,Z5353,Z372,Z372⟩,⟨Z1466,(R Z6408 u89 89),Z1466,Z1466⟩,⟨Z2295,Z7458,Z2295,Z2295⟩,Z3359⟩,⟨⟨(R Z667 u73 73),Z5649,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1712,Z6728,Z1712,Z1712⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7610,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3641⟩,⟨⟨Z990,Z5809,Z990,Z990⟩,⟨Z1899,Z6891,Z1899,Z1899⟩,(R u119 (R Z2835 u117 117) 119),Z3861⟩⟩,⟨⟨⟨Z261,Z5164,Z261,Z261⟩,⟨(R u96 Z1245 96),(R Z6128 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z7126 u89 89),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,(R u61 Z3109 61)⟩,⟨⟨(R u74 Z501 74),Z5379,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1546 96),(R Z6500 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),(R Z7496 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3433⟩,⟨⟨Z739,Z5699,Z739,Z739⟩,⟨Z1770,Z6785,Z1770,Z1770⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7710 u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3677⟩,⟨⟨Z1025,Z5851,Z1025,Z1025⟩,⟨Z1943,Z6949,Z1943,Z1943⟩,(R u61 (R u49 Z2898 49) 61),Z4760⟩⟩,⟨⟨⟨Z293,Z5233,Z293,Z293⟩,⟨(R u74 Z1347 74),Z6296,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2197,(R Z7400 u89 89),Z2197,Z2197⟩,(R u61 Z3167 61)⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5415,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1582 32),Z6564,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),Z7533,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5739,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z6810,Z1822,Z1822⟩,⟨Z2670,Z7757,Z2670,Z2670⟩,Z3771⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z5914,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1978,Z6993,Z1978,Z1978⟩,(R Z2971 u50 50),Z4858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4874,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1095,Z5956,Z1095,Z1095⟩,⟨(R u119 Z2006 119),(R Z7004 u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2993⟩,⟨⟨(R Z299 u66 66),Z5263,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1360,Z6310,Z1360,Z1360⟩,⟨(R u105 (R u75 Z2219 75) 105),(R Z7406 u118 118),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z565,Z5472,Z565,Z565⟩,⟨(R u96 Z1603 96),Z6592,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),(R Z7541 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3501⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5746,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R Z6830 u89 89),Z1845,Z1845⟩,⟨Z2678,(R Z7771 u118 118),Z2678,Z2678⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5007,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1165,(R Z6012 u118 118),Z1165,Z1165⟩,⟨(R u48 Z2044 48),Z7076,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3031⟩,⟨⟨Z347,Z5308,Z347,Z347⟩,⟨(R u32 Z1431 32),Z6344,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R Z7441 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3322⟩,⟨⟨Z634,Z5548,Z634,Z634⟩,⟨(R u96 Z1648 96),(R Z6678 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),Z7591,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩,⟨⟨Z967,Z5784,Z967,Z967⟩,⟨Z1868,Z6854,Z1868,Z1868⟩,(R Z2757 u50 50),Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5137,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1218 32),(R Z6084 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 Z2110 105),Z7099,(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3078⟩,⟨⟨Z380,Z5364,Z380,Z380⟩,⟨(R u61 Z1485 61),Z6420,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨(R u105 Z2326 105),Z7466,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3385⟩,⟨⟨(R Z694 u10 10),Z5661,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6738,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2550 113),(R (R Z7692 u89 89) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3649⟩,⟨⟨Z999,Z5814,Z999,Z999⟩,⟨(R (R Z1920 u97 97) u117 117),Z6932,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R Z2861 u55 55),Z3868⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5184,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u9 Z1260 9),Z6146,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z7137,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,(R u61 Z3119 61)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5393,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1557 96),(R (R Z6516 u89 89) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R Z7516 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3451⟩,⟨⟨(R u75 Z761 75),Z5706,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1796,Z6793,Z1796,Z1796⟩,⟨(R u113 Z2617 113),(R Z7730 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩,⟨⟨Z1031,Z5863,Z1031,Z1031⟩,⟨Z1957,Z6961,Z1957,Z1957⟩,(R u113 Z2921 113),Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4900,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u21 21),Z5980,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2014,Z7013,Z2014,Z2014⟩,Z2997⟩,⟨⟨Z310,Z5267,Z310,Z310⟩,⟨(R u75 Z1394 75),Z6317,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z7413,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5478,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1607 96),Z6606,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R Z7558 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3512⟩,⟨⟨Z924,Z5750,Z924,Z924⟩,⟨Z1850,(R Z6836 u89 89),Z1850,Z1850⟩,⟨(R u49 Z2687 49),Z7785,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3814⟩⟩,⟨⟨⟨Z173,Z5027,Z173,Z173⟩,⟨(R u119 Z1181 119),Z6032,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2050 48),Z7082,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3046⟩,⟨⟨Z352,Z5312,Z352,Z352⟩,⟨(R u96 Z1446 96),Z6368,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z7447,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3333⟩,⟨⟨Z653,Z5583,Z653,Z653⟩,⟨(R u96 Z1652 96),Z6713,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),Z7597,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3619⟩,⟨⟨Z980,Z5788,Z980,Z980⟩,⟨Z1873,Z6861,Z1873,Z1873⟩,(R u119 Z2822 119),Z3854⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5144,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1232 96),Z6110,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z7105,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,Z3100⟩,⟨⟨Z403,Z5371,Z403,Z403⟩,⟨(R u32 Z1520 32),Z6440,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2336,(R Z7480 u118 118),Z2336,Z2336⟩,Z3393⟩,⟨⟨(R u74 Z703 74),Z5670,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1755,Z6745,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z7699 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3660⟩,⟨⟨Z1016,Z5830,Z1016,Z1016⟩,⟨Z1925,Z6937,Z1925,Z1925⟩,Z2866,Z3875⟩⟩,⟨⟨⟨Z277,Z5189,Z277,Z277⟩,⟨(R Z1276 u17 17),(R Z6152 u118 118),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u105 Z2170 105),Z7149,(R u105 Z2170 105),(R u105 Z2170 105)⟩,(R u61 Z3127 61)⟩,⟨⟨(R u75 Z545 75),Z5408,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1561 96),Z6536,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2387 112),Z7522,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5716,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1814 u97 97),Z6798,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2647,Z7738,Z2647,Z2647⟩,Z3760⟩,⟨⟨Z1039,Z5867,Z1039,Z1039⟩,⟨(R Z1971 u118 118),(R Z6982 u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2958,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4916,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1124 85),Z5990,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u119 Z2020 119),(R Z7029 u118 118),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3005⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5284,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u75 Z1405 75),Z6326,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2235 75),(R Z7418 u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 Z601 75),Z5504,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1631 32),Z6620,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2462 48),(R Z7579 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3555⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5764,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1857,Z6842,Z1857,Z1857⟩,⟨Z2743,Z7805,Z2743,Z2743⟩,Z3827⟩⟩,⟨⟨⟨Z185,Z5056,Z185,Z185⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6048,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2065 112),Z7087,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3050⟩,⟨⟨Z357,Z5330,Z357,Z357⟩,⟨(R u96 Z1456 96),Z6392,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z7453,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3351⟩,⟨⟨Z660,Z5614,Z660,Z660⟩,⟨(R u96 Z1656 96),Z6722,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),Z7606,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3635⟩,⟨⟨(R Z986 u81 81),Z5806,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6886,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u119 Z2832 119),Z3858⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5156,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1241 96),Z6118,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z7122 u89 89),Z2136,Z2136⟩,(R u61 Z3106 61)⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),Z5376,(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨(R u32 Z1533 32),(R Z6497 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z7491,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨Z721,Z5686,Z721,Z721⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6782 u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2603 113),(R Z7706 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3668⟩,⟨⟨Z1022,Z5847,Z1022,Z1022⟩,⟨Z1931,Z6943,Z1931,Z1931⟩,(R Z2892 u118 118),Z4743⟩⟩,⟨⟨⟨Z287,Z5224,Z287,Z287⟩,⟨Z1329,Z6160,Z1329,Z1329⟩,⟨(R u74 Z2180 74),(R Z7165 u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u61 Z3164 61)⟩,⟨⟨(R u75 Z556 75),Z5412,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1578 32),Z6548,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),Z7528,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5724,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1819,(R Z6807 u89 89),Z1819,Z1819⟩,⟨(R (R Z2652 u50 50) u51 51),Z7745,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3765⟩,⟨⟨(R u85 Z1071 85),Z5871,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R Z1975 u118 118),(R (R Z6987 u89 89) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z2967 u50 50),Z4850⟩⟩⟩,⟨⟨⟨⟨Z158,Z4942,Z158,Z158⟩,⟨Z1138,Z5998,Z1138,Z1138⟩,⟨(R u48 Z2032 48),(R Z7071 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3020 u51 51)⟩,⟨⟨Z333,Z5304,Z333,Z333⟩,⟨(R u32 Z1419 32),(R Z6331 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z7435 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u9 Z619 9),Z5526,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1644 96),(R Z6656 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z7585 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3564⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5775,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1863,Z6848,Z1863,Z1863⟩,⟨Z2750,Z7815,Z2750,Z2750⟩,Z3831⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5072,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1209 32),Z6064,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z7093,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3067⟩,⟨⟨Z374,Z5359,Z374,Z374⟩,⟨(R u61 Z1473 61),Z6412,(R u61 Z1473 61),(R u61 Z1473 61)⟩,⟨(R u61 Z2303 61),Z7459,(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3372⟩,⟨⟨(R Z669 u73 73),Z5652,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1723,Z6733,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z7630,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3642⟩,⟨⟨Z991,Z5810,Z991,Z991⟩,⟨Z1901,Z6892,Z1901,Z1901⟩,(R u119 (R Z2836 u117 117) 119),Z3862⟩⟩,⟨⟨⟨Z262,Z5167,Z262,Z262⟩,⟨(R u96 Z1247 96),Z6132,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2159 u10 10) u41 41),Z7131,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,(R u61 Z3111 61)⟩,⟨⟨(R u74 Z504 74),Z5380,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1547 96),(R Z6502 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z7499,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩,⟨⟨(R Z746 u11 11),Z5700,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6787,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7718 u89 89) u118 118),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3680⟩,⟨⟨Z1027,Z5857,Z1027,Z1027⟩,⟨Z1950,Z6950,Z1950,Z1950⟩,(R u49 Z2902 49),Z4763⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5256,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1350 74),Z6298,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2206,Z7401,Z2206,Z2206⟩,Z3184⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5416,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1599 96),Z6572,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R Z7534 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3495⟩,⟨⟨Z883,Z5740,Z883,Z883⟩,⟨Z1828,Z6812,Z1828,Z1828⟩,⟨Z2673,(R Z7760 u118 118),Z2673,Z2673⟩,Z3773⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5922,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1988,Z6995,Z1988,Z1988⟩,Z2982,Z4860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z4875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z5958,Z1111,Z1111⟩,⟨Z2007,Z7006,Z2007,Z2007⟩,Z2994⟩,⟨⟨Z300,Z5264,Z300,Z300⟩,⟨Z1371,Z6312,Z1371,Z1371⟩,⟨(R u75 Z2224 75),Z7408,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3211⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5473,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1604 96),Z6594,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),Z7543,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3505⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5747,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1846,(R Z6831 u89 89),Z1846,Z1846⟩,⟨Z2679,Z7773,Z2679,Z2679⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5013,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1175 85),Z6018,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2045 48),(R Z7077 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3032⟩,⟨⟨Z349,Z5309,Z349,Z349⟩,⟨(R u32 Z1432 32),Z6350,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R Z7442 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3326⟩,⟨⟨Z646,Z5574,Z646,Z646⟩,⟨(R u96 Z1649 96),(R Z6680 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R Z7592 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3615⟩,⟨⟨Z968,Z5785,Z968,Z968⟩,⟨Z1869,Z6857,Z1869,Z1869⟩,(R Z2759 u50 50),Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5139,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1219 32),Z6092,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u105 Z2112 105),Z7101,(R u105 Z2112 105),(R u105 Z2112 105)⟩,Z3086⟩,⟨⟨Z386,Z5368,Z386,Z386⟩,⟨(R u85 Z1500 85),Z6428,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u105 Z2328 105),(R Z7474 u118 118),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3388⟩,⟨⟨Z695,Z5662,Z695,Z695⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6740,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2551 113),(R Z7694 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3651⟩,⟨⟨Z1001,Z5815,Z1001,Z1001⟩,⟨(R (R Z1922 u97 97) u117 117),Z6933,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R Z2862 u55 55),Z3869⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5185,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u9 Z1264 9),Z6148,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u105 Z2167 105),(R Z7140 u118 118),(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R u61 Z3121 61)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5394,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),(R Z6524 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R (R Z7517 u89 89) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3452⟩,⟨⟨(R u75 Z767 75),Z5707,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1798,(R Z6795 u89 89),Z1798,Z1798⟩,⟨Z2628,Z7733,Z2628,Z2628⟩,Z3756⟩,⟨⟨Z1036,Z5864,Z1036,Z1036⟩,⟨Z1959,Z6962,Z1959,Z1959⟩,(R u113 (R u105 Z2927 105) 113),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4902,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1119 u21 21),(R Z5985 u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u119 Z2015 119),Z7014,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2998⟩,⟨⟨Z320,Z5269,Z320,Z320⟩,⟨Z1395,Z6318,Z1395,Z1395⟩,⟨(R u105 Z2229 105),Z7414,(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3264⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5479,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1627 32),Z6607,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),(R Z7559 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3514⟩,⟨⟨Z927,Z5751,Z927,Z927⟩,⟨Z1852,(R Z6837 u89 89),Z1852,Z1852⟩,⟨(R u61 (R u49 Z2698 49) 61),(R Z7788 u118 118),(R u61 (R u49 Z2698 49) 61),(R u61 (R u49 Z2698 49) 61)⟩,Z3816⟩⟩,⟨⟨⟨Z174,Z5028,Z174,Z174⟩,⟨(R u85 Z1186 85),Z6042,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2058 112),(R Z7084 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3047⟩,⟨⟨Z353,Z5316,Z353,Z353⟩,⟨(R u96 Z1450 96),Z6372,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R Z7448 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3335⟩,⟨⟨Z654,Z5585,Z654,Z654⟩,⟨(R u96 Z1653 96),Z6716,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),Z7599,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3620⟩,⟨⟨(R Z983 u81 81),Z5791,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1874,(R Z6869 u118 118),Z1874,Z1874⟩,(R u119 Z2823 119),Z3855⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5145,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u96 Z1235 96),Z6112,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),(R Z7118 u89 89),(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,Z3101⟩,⟨⟨Z404,Z5372,Z404,Z404⟩,⟨(R u32 Z1522 32),Z6444,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2339 105),(R Z7481 u118 118),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3394⟩,⟨⟨(R u74 Z704 74),Z5671,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1759 u97 97),Z6746,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2558 113),(R (R Z7700 u89 89) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3661⟩,⟨⟨Z1017,Z5832,Z1017,Z1017⟩,⟨Z1927,Z6938,Z1927,Z1927⟩,(R u119 Z2872 119),Z3880⟩⟩,⟨⟨⟨Z281,Z5191,Z281,Z281⟩,⟨Z1307,Z6157,Z1307,Z1307⟩,⟨(R u105 (R u74 Z2171 74) 105),Z7160,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,(R u61 Z3130 61)⟩,⟨⟨(R u75 Z546 75),Z5409,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1573 32),Z6540,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),Z7523,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5717,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1815 u97 97),Z6800,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2648,Z7739,Z2648,Z2648⟩,Z3762⟩,⟨⟨Z1040,Z5868,Z1040,Z1040⟩,⟨Z1972,(R Z6983 u89 89),Z1972,Z1972⟩,Z2959,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4926,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1126 85),Z5992,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2021,Z7034,Z2021,Z2021⟩,Z3006⟩,⟨⟨Z328,Z5287,Z328,Z328⟩,⟨(R u75 Z1406 75),Z6328,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2243 48),Z7420,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z605 74),Z5505,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1636 32),Z6621,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2465 48),(R Z7580 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3559⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5765,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1858,(R Z6843 u118 118),Z1858,Z1858⟩,⟨Z2744,Z7806,Z2744,Z2744⟩,Z3828⟩⟩,⟨⟨⟨Z186,Z5062,Z186,Z186⟩,⟨(R u119 (R u85 Z1190 85) 119),Z6052,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2067 112),Z7089,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3051⟩,⟨⟨Z359,Z5336,Z359,Z359⟩,⟨(R u96 Z1457 96),Z6396,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),Z7455,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3352⟩,⟨⟨(R Z665 u73 73),Z5623,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1657 96),Z6723,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R Z7607 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3637⟩,⟨⟨(R Z988 u81 81),Z5807,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6888,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u119 Z2833 119),Z3859⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5160,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u96 Z1242 96),Z6120,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2150,(R (R Z7123 u89 89) u118 118),Z2150,Z2150⟩,(R u61 Z3107 61)⟩,⟨⟨(R u74 Z497 74),Z5377,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1534 32),(R Z6498 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z7492,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3410⟩,⟨⟨Z724,Z5692,Z724,Z724⟩,⟨(R (R Z1763 u66 66) u97 97),Z6783,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2604 113),(R (R Z7707 u89 89) u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3670⟩,⟨⟨Z1023,Z5849,Z1023,Z1023⟩,⟨Z1932,Z6944,Z1932,Z1932⟩,Z2893,Z4757⟩⟩,⟨⟨⟨Z288,Z5225,Z288,Z288⟩,⟨(R Z1330 u10 10),Z6164,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2182 74),Z7170,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u61 Z3165 61)⟩,⟨⟨(R u75 Z557 75),Z5413,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1579 32),(R Z6552 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z7529,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5727,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,Z6808,Z1820,Z1820⟩,⟨Z2664,Z7746,Z2664,Z2664⟩,Z3767⟩,⟨⟨(R u85 Z1076 85),Z5872,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R Z1976 u118 118),(R Z6989 u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2968 u50 50),Z4854⟩⟩⟩,⟨⟨⟨⟨Z159,Z4951,Z159,Z159⟩,⟨(R Z1147 u118 118),Z6000,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2038 48),Z7072,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3021 u51 51)⟩,⟨⟨Z334,Z5305,Z334,Z334⟩,⟨(R u32 Z1420 32),(R Z6332 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R Z7436 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z621,Z5529,Z621,Z621⟩,⟨(R u96 Z1645 96),Z6662,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),(R Z7586 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3566⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5776,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1865,Z6850,Z1865,Z1865⟩,⟨Z2754,(R Z7835 u118 118),Z2754,Z2754⟩,Z3832⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5087,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1210 32),Z6068,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),(R Z7096 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3074⟩,⟨⟨Z377,Z5360,Z377,Z377⟩,⟨(R u61 Z1476 61),Z6414,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨(R u61 Z2305 61),Z7462,(R u61 Z2305 61),(R u61 Z2305 61)⟩,Z3378⟩,⟨⟨Z671,Z5653,Z671,Z671⟩,⟨(R (R Z1733 u33 33) u50 50),Z6734,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2508 113),(R Z7688 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3644⟩,⟨⟨Z992,Z5811,Z992,Z992⟩,⟨Z1906,Z6895,Z1906,Z1906⟩,(R u119 (R Z2837 u117 117) 119),Z3863⟩⟩,⟨⟨⟨Z263,Z5178,Z263,Z263⟩,⟨Z1255,Z6134,Z1255,Z1255⟩,⟨(R Z2162 u10 10),(R Z7132 u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u61 Z3114 61)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5381,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),(R Z6504 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z7512 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436⟩,⟨⟨(R Z747 u11 11),Z5702,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6788 u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7720 u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3707⟩,⟨⟨Z1028,Z5859,Z1028,Z1028⟩,⟨Z1951,Z6951,Z1951,Z1951⟩,(R u61 (R u49 Z2904 49) 61),Z4773⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5257,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u74 Z1352 74),Z6300,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2212 u11 11) u41 41),Z7402,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,(R (R Z3205 u118 118) u125 125)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5417,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1600 96),Z6578,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),Z7536,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3496⟩,⟨⟨Z894,Z5743,Z894,Z894⟩,⟨Z1832,(R Z6813 u118 118),Z1832,Z1832⟩,⟨Z2675,(R Z7761 u118 118),Z2675,Z2675⟩,Z3774⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5930,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1990,Z6998,Z1990,Z1990⟩,Z2986,Z4865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4878,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1113,Z5970,Z1113,Z1113⟩,⟨(R u119 Z2009 119),Z7010,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2995⟩,⟨⟨Z308,Z5265,Z308,Z308⟩,⟨Z1375,Z6314,Z1375,Z1375⟩,⟨(R u105 Z2226 105),Z7409,(R u105 Z2226 105),(R u105 Z2226 105)⟩,(R u61 Z3223 61)⟩,⟨⟨(R Z590 u11 11),Z5476,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1605 96),Z6596,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),Z7544,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3506⟩,⟨⟨Z920,Z5748,Z920,Z920⟩,⟨Z1847,(R Z6833 u89 89),Z1847,Z1847⟩,⟨Z2680,Z7774,Z2680,Z2680⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5020,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1177 85),Z6020,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2047 48),Z7079,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3035⟩,⟨⟨Z350,Z5310,Z350,Z350⟩,⟨(R u96 Z1440 96),(R Z6358 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z7444,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3328⟩,⟨⟨Z647,Z5576,Z647,Z647⟩,⟨(R u96 Z1650 96),(R Z6684 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),Z7594,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3616⟩,⟨⟨Z972,Z5786,Z972,Z972⟩,⟨Z1870,(R Z6858 u118 118),Z1870,Z1870⟩,(R u119 Z2820 119),Z3849⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5140,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u32 Z1221 32),Z6095,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 Z2115 105),(R Z7102 u118 118),(R u105 Z2115 105),(R u105 Z2115 105)⟩,Z3098⟩,⟨⟨Z400,Z5369,Z400,Z400⟩,⟨(R u85 Z1506 85),(R Z6432 u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u105 Z2332 105),Z7476,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3390⟩,⟨⟨(R Z697 u10 10),Z5668,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1749,Z6742,Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R Z7695 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3652⟩,⟨⟨Z1005,Z5816,Z1005,Z1005⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6935 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R Z2864 u55 55),Z3870⟩⟩,⟨⟨⟨Z275,Z5186,Z275,Z275⟩,⟨(R u9 Z1266 9),(R Z6149 u118 118),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u105 Z2168 105),Z7142,(R u105 Z2168 105),(R u105 Z2168 105)⟩,(R u61 Z3124 61)⟩,⟨⟨(R u75 Z543 75),Z5404,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1559 96),(R Z6528 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R Z7519 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3454⟩,⟨⟨Z774,Z5713,Z774,Z774⟩,⟨Z1800,Z6796,Z1800,Z1800⟩,⟨Z2645,Z7735,Z2645,Z2645⟩,Z3758⟩,⟨⟨Z1037,Z5865,Z1037,Z1037⟩,⟨Z1963,Z6963,Z1963,Z1963⟩,(R u113 (R u105 Z2933 105) 113),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4903,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,(R Z5986 u89 89),Z1121,Z1121⟩,⟨(R u119 Z2017 119),(R Z7022 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2999⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5274,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u75 Z1396 75),Z6319,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z7415,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5480,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1628 32),Z6608,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),Z7564,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3515⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5752,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1854,Z6839,Z1854,Z1854⟩,⟨Z2736,(R Z7789 u118 118),Z2736,Z2736⟩,Z3823⟩⟩,⟨⟨⟨Z175,Z5053,Z175,Z175⟩,⟨(R u119 (R u85 Z1187 85) 119),Z6044,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2061 112),Z7085,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3048⟩,⟨⟨Z354,Z5317,Z354,Z354⟩,⟨(R u96 Z1451 96),Z6380,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z7450,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337⟩,⟨⟨Z658,Z5586,Z658,Z658⟩,⟨(R u96 Z1654 96),(R Z6720 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R Z7600 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3632⟩,⟨⟨(R Z984 u81 81),Z5801,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1892 u33 33),(R Z6875 u118 118),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u119 Z2830 119),Z3856⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5146,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z6114,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),(R Z7119 u89 89),(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,Z3103⟩,⟨⟨Z405,Z5373,Z405,Z405⟩,⟨(R u32 Z1530 32),(R Z6494 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2345 u125 125),Z7486,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3395⟩,⟨⟨(R u74 Z714 74),Z5679,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6779,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2574 u118 118),(R Z7702 u89 89),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3663⟩,⟨⟨Z1018,Z5834,Z1018,Z1018⟩,⟨Z1929,Z6940,Z1929,Z1929⟩,(R u119 Z2873 119),Z3881⟩⟩,⟨⟨⟨Z282,Z5192,Z282,Z282⟩,⟨Z1316,Z6158,Z1316,Z1316⟩,⟨(R u105 (R u74 Z2172 74) 105),Z7161,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,(R u61 Z3131 61)⟩,⟨⟨(R u75 Z547 75),Z5410,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1575 32),Z6545,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),Z7525,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5720,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1817 u97 97),(R Z6801 u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7742,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3763⟩,⟨⟨Z1041,Z5869,Z1041,Z1041⟩,⟨(R Z1973 u118 118),(R Z6984 u89 89),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2962,Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4932,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1127 85),Z5994,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u119 Z2022 119),Z7068,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3009⟩,⟨⟨Z329,Z5290,Z329,Z329⟩,⟨(R Z1408 u89 89),(R Z6329 u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2247 48),Z7421,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z606 74),Z5506,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1642 32),Z6623,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R Z7582 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3560⟩,⟨⟨Z936,Z5771,Z936,Z936⟩,⟨Z1859,Z6845,Z1859,Z1859⟩,⟨Z2748,(R Z7809 u118 118),Z2748,Z2748⟩,Z3829⟩⟩,⟨⟨⟨Z187,Z5068,Z187,Z187⟩,⟨(R u119 Z1192 119),(R Z6058 u89 89),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2070 112),(R Z7090 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3052⟩,⟨⟨Z360,Z5337,Z360,Z360⟩,⟨(R u96 Z1458 96),(R Z6406 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2292,(R Z7456 u118 118),Z2292,Z2292⟩,Z3357⟩,⟨⟨(R Z666 u73 73),Z5624,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1658 96),(R Z6726 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2499 49),Z7609,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3639⟩,⟨⟨Z989,Z5808,Z989,Z989⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6890 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u119 (R Z2834 u117 117) 119),Z3860⟩⟩,⟨⟨⟨Z247,Z5163,Z247,Z247⟩,⟨(R u96 Z1244 96),(R Z6126 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2153,(R Z7125 u89 89),Z2153,Z2153⟩,(R u61 Z3108 61)⟩,⟨⟨(R u74 Z498 74),Z5378,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1535 32),(R Z6499 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),Z7493,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3432⟩,⟨⟨Z738,Z5697,Z738,Z738⟩,⟨Z1765,Z6784,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z7709 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672⟩,⟨⟨Z1024,Z5850,Z1024,Z1024⟩,⟨Z1934,(R Z6948 u89 89),Z1934,Z1934⟩,(R u49 Z2895 49),Z4759⟩⟩,⟨⟨⟨Z289,Z5230,Z289,Z289⟩,⟨(R Z1333 u10 10),Z6294,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2189,Z7398,Z2189,Z2189⟩,(R u61 Z3166 61)⟩,⟨⟨(R u75 Z558 75),Z5414,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1580 32),Z6560,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z7531,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5734,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z6809,Z1821,Z1821⟩,⟨Z2669,(R Z7754 u118 118),Z2669,Z2669⟩,Z3769⟩,⟨⟨(R u85 Z1082 85),Z5895,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1977,Z6992,Z1977,Z1977⟩,(R Z2970 u50 50),Z4857⟩⟩⟩,⟨⟨⟨⟨Z160,Z5001,Z160,Z160⟩,⟨Z1148,Z6006,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z7073,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3023 u51 51)⟩,⟨⟨Z336,Z5306,Z336,Z336⟩,⟨(R u32 Z1424 32),Z6338,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R Z7438 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3318⟩,⟨⟨Z622,Z5543,Z622,Z622⟩,⟨(R u96 Z1646 96),Z6664,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),Z7588,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3568⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5778,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1866,(R Z6851 u118 118),Z1866,Z1866⟩,(R Z2755 u50 50),Z3842⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5103,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1215 32),Z6072,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z7097,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3075⟩,⟨⟨Z378,Z5362,Z378,Z378⟩,⟨(R u61 Z1479 61),Z6416,(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨(R u61 Z2311 61),(R Z7463 u118 118),(R u61 Z2311 61),(R u61 Z2311 61)⟩,Z3380⟩,⟨⟨(R Z692 u10 10),Z5658,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6735,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2512 113),(R Z7689 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩,⟨⟨Z993,Z5812,Z993,Z993⟩,⟨Z1912,(R Z6896 u118 118),Z1912,Z1912⟩,(R u119 (R Z2839 u117 117) 119),Z3864⟩⟩,⟨⟨⟨Z267,Z5179,Z267,Z267⟩,⟨(R u9 Z1257 9),Z6136,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u105 Z2164 105),Z7134,(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R u61 Z3115 61)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5388,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1549 96),(R Z6512 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R Z7513 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨Z748,Z5704,Z748,Z748⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6790,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R (R Z7724 u89 89) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3708⟩,⟨⟨Z1029,Z5860,Z1029,Z1029⟩,⟨Z1954,(R Z6954 u118 118),Z1954,Z1954⟩,(R u49 Z2908 49),Z4774⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5259,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u74 Z1353 74),(R Z6306 u89 89),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u105 Z2217 105),Z7403,(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R (R Z3206 u118 118) u125 125)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5453,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1601 96),Z6580,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),Z7537,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3498⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5744,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1834,Z6815,Z1834,Z1834⟩,⟨Z2676,Z7766,Z2676,Z2676⟩,Z3793⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R Z5934 u118 118),(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R Z2001 u55 55),Z7001,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2988,Z4868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30664 ok30664)
