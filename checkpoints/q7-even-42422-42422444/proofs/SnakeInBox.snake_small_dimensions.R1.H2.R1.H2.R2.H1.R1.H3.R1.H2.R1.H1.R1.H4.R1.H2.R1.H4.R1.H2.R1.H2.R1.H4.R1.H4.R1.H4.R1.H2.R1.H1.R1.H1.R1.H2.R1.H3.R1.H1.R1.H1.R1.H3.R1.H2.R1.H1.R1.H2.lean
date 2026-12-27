import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s38950 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3342691) (lf 108858899480598) (lf 286731)) (node (lf 11879686309) (lf 8043744270026546003992) (lf 11879686309) (lf 11879686309)) (node (lf 5436465227) (lf 8855355999663247949896) (lf 5436465227) (lf 5436465227)) (node (lf 2007283) (lf 1044943976006484038) (lf 2007283) (lf 2007283))) (node (node (lf 113809185431687) (lf 918813493921341456) (lf 9224480007033692536858) (lf 113809185431687)) (node (lf 16443154597) (lf 8043564129339985739806) (lf 16443154597) (lf 16443154597)) (node (lf 48934106587159) (lf 9150566962934502342742) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 1125977980355592200) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404224882845128286218) (lf 963869282075574307) (lf 9002920943954426413126) (lf 10404224882845128286218)) (node (lf 12685107373) (lf 7896134297435675148328) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 945844441829752844) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 747674506507763724) (lf 3187075) (lf 3187075))) (node (node (lf 125906229502117) (lf 7526983229984559317008) (lf 125906229502117) (lf 125906229502117)) (node (lf 179226167328839) (lf 8043744282121173909550) (lf 179226167328839) (lf 179226167328839)) (node (lf 133056343867586) (lf 137449758998550) (lf 133056343867586) (lf 133056343867586)) (node (lf 3391789) (lf 738668411462385678) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 135247849947158) (lf 40134926082057)) (node (lf 1450033) (lf 9150296715071022415900) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 9371927884122838220872) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104664576213) (lf 1157560357721391178) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398537) (lf 878304192388087836) (lf 7748542328248197529636) (lf 44533509398537)) (node (lf 3825655861) (lf 8043681222930297585694) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101266) (lf 9372063014101892137072) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702429936701104186) (lf 1098962979258581000) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 85837127663781805736280076) (lf 981894675969933347) (lf 1098989367538319434) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 9372026945722454507560) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 738668412871671822) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 9002749775282748817420) (lf 3178761) (lf 3178761))) (node (node (lf 100616656707719) (lf 7896026197850478526480) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436416071) (lf 9150566944242804670516) (lf 5436416071) (lf 5436416071)) (node (lf 66527500509225) (lf 1098966830100152346) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 9002902898769591320590) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 7748380193164053757978) (lf 42334217805837)) (node (lf 16174686381) (lf 7379535384781250838556) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 8855419052257054507084) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040562678857908) (lf 1157562558757945448) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12147990661) (lf 981871586225446942) (lf 1125990074984267812) (lf 12147990661)) (node (lf 12416524441) (lf 9150666011339979096094) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 88521021014024) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366077) (lf 1125991174495322120) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614550798358) (lf 1144027563506122787) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 8855392013067104190508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1044923633766301710) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 9224281840953506480140) (lf 3293463) (lf 3293463))) (node (node (lf 57727649128487) (lf 9150666003643397701648) (lf 57727649128487) (lf 57727649128487)) (node (lf 50032947060747) (lf 8855401025763917086774) (lf 50032947060747) (lf 50032947060747)) (node (lf 9150634525732254580904) (lf 1044925284308811812) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 1098956382189486094) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171471) (lf 3539325) (lf 9002920919765170602010) (lf 1171471)) (node (lf 1387141674337476644) (lf 9150566931048665137180) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1089990970819895490) (lf 9298140911126400680014) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 135805995245751) (lf 945832893064773640) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1253401) (lf 963864884028997667) (lf 9224281855247157641254) (lf 1253401)) (node (lf 1532059) (lf 8855256902879259574312) (lf 1532059) (lf 1532059)) (node (lf 122610245066955) (lf 141303753916424) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186634616894) (lf 1108000964973576200) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 303139) (lf 1135043453861691427) (lf 303139) (lf 303139)) (node (lf 9445588753034933305504) (lf 9150485876150976970798) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 91270269943830) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 1125977980355657742) (lf 3522847) (lf 3522847))) (node (node (lf 1044931881915957412) (lf 7527028270378879615000) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5167996941) (lf 7896134307331279798330) (lf 5167996941) (lf 5167996941)) (node (lf 201219084517422) (lf 945847192018108454) (lf 201219084517422) (lf 201219084517422)) (node (lf 3342675) (lf 945846087204503574) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 945866977925742614) (lf 1597575)) (node (lf 12684992653) (lf 9372062965723380514840) (lf 12684992653) (lf 12684992653)) (node (lf 5302214671) (lf 7896134315027861192776) (lf 5302214671) (lf 5302214671)) (node (lf 16846315731) (lf 1098987171535028294) (lf 16846315731) (lf 16846315731))) (node (node (lf 113810124955783) (lf 1080943082922598416) (lf 8560036937906308562980) (lf 113810124955783)) (node (lf 65424633159703) (lf 7379517371482252951582) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 9298239994716249522262) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456441) (lf 111055640641544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407194837147) (lf 963870381587218467) (lf 9224317901636362715206) (lf 120407194837147)) (node (lf 12685058205) (lf 8855392010868080934952) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 141296640294924) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 6051225687487578062860) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682362613892) (lf 8855148803294062952464) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023060679) (lf 9371927869829187059758) (lf 127008023060679) (lf 127008023060679)) (node (lf 134155989721252) (lf 747686059164614682) (lf 134155989721252) (lf 134155989721252)) (node (lf 3440943) (lf 7305658328797149446158) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 1126035154961088534) (lf 1812045835)) (node (lf 3288703017) (lf 7379454319987958022172) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 9372062992111659581512) (lf 5436465229) (lf 5436465229)) (node (lf 136905641205973) (lf 1157552661676752978) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 97316511015053) (lf 1080949679992365084) (lf 9076707901557701165092) (lf 97316511015053)) (node (lf 3825639449) (lf 9298077834343338311710) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 88521021857818) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 891802890870751240) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14832345229) (lf 954875276826345507) (lf 1108000964973789266) (lf 14832345229)) (node (lf 12819325103) (lf 7527082324569524437036) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 747675612126429198) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 7453232280287582666764) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 7527109330774125920272) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8043618185729653817398) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361843598065704) (lf 1125988427864424474) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440961) (lf 8560199055398266290190) (lf 3440961) (lf 3440961)))) (node (node (node (lf 95118293082253) (lf 3506553) (lf 9076545766473557393434) (lf 95118293082253)) (node (lf 8855234388183685070992) (lf 8855274910680699322396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 9298239989218691383372) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 137449758998636) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 98966516727940) (lf 1134993975837745182) (lf 7453376409769309945894) (lf 98966516727940)) (node (lf 67624193450011) (lf 7379481348182792060968) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 141300532297736) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 1098987168514752520) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581619609754) (lf 1080981565829988387) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564833) (lf 9150666019036560490540) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 78073983500302) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 9076842996352382992396) (lf 3473689) (lf 3473689))) (node (node (lf 89464347826477860678582308) (lf 5829873772398985314328) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1486230763086635018) (lf 9150566945342316298294) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727060930605) (lf 1098968479837356068) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 9224470993237368012814) (lf 3342663) (lf 3342663)))) (node (node (node (lf 25840603766799) (lf 3539327) (lf 945840591391571994) (lf 25840603766799)) (node (lf 11363716799950966136868) (lf 9372026939125384740892) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7852433491) (lf 9372026966613175435342) (lf 7852433491) (lf 7852433491)) (node (lf 135805189939383) (lf 1125976880843948040) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330573028833030774792) (lf 1135001672419213347) (lf 9224317884044176670758) (lf 10330573028833030774792)) (node (lf 1548349) (lf 8043618178033072422952) (lf 1548349) (lf 1548349)) (node (lf 138003676356763) (lf 1157503178955145228) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153061709118423230) (lf 1126035154961088520) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10773132750418941878306) (lf 7379382255796850196496) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5704884297) (lf 8855355985369596788782) (lf 5704884297) (lf 5704884297)) (node (lf 2105561) (lf 111061479538710) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 7453178238191565750286) (lf 3260709) (lf 3260709))) (node (node (lf 12550791341) (lf 7379517368183718068248) (lf 12550791341) (lf 12550791341)) (node (lf 7315628109) (lf 8043735281518988918842) (lf 7315628109) (lf 7315628109)) (node (lf 7584194665) (lf 91270270517286) (lf 7584194665) (lf 7584194665)) (node (lf 3375457) (lf 1107975676205760534) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1351813) (lf 3309933) (lf 115455969345558) (lf 1351813)) (node (lf 3154436111) (lf 6715326497336932417564) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 9371873840927309676616) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 1126008769299300422) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927828394321764486) (lf 963853888912646168) (lf 9224119724561060380708) (lf 927828394321764486)) (node (lf 12416639143) (lf 9371765731446508404766) (lf 12416639143) (lf 12416639143)) (node (lf 135804250415315) (lf 9372081014206750490710) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 137447140933640) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119857371906203) (lf 1144014369366392867) (lf 9076897071433748742214) (lf 119857371906203)) (node (lf 16980091037) (lf 9298122875837170237480) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 1125988426924900364) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 9076491715581447454732) (lf 3318163) (lf 3318163))) (node (node (lf 10846928735012546469922) (lf 7895963147455695224848) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127007486173319) (lf 9372062977818008420398) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781959) (lf 909815645750247450) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 747675610717143054) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033385995) (lf 3309941) (lf 7748371185964799000602) (lf 5033385995)) (node (lf 7583703081) (lf 8043555121041219354652) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 9150512914241415659596) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461493) (lf 1157559258746617938) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7674638256168252850316) (lf 774706000279396382) (lf 9076743930354720194596) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 8043735266125826129950) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 141303753916449) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 1107975676205760520) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 34636696870935) (lf 1135019264605519907) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 7600977387255553949740) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 909805195020738574) (lf 6375989279) (lf 6375989279)) (node (lf 3293455) (lf 9076545758776975998988) (lf 3293455) (lf 3293455))) (node (node (lf 1035923583082487942) (lf 9150485859658302554128) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107132035271) (lf 9371846809433940754486) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 747687706754334756) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 9224281842053018107918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093893) (lf 3195259) (lf 8560181047596826542106) (lf 112710479093893)) (node (lf 16308986039) (lf 7527172387765978988572) (lf 16308986039) (lf 16308986039)) (node (lf 185823237144659) (lf 9372081008709192351820) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684412239320891446) (lf 1126035157578367094) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 116560313417860) (lf 963862685005709347) (lf 9002902911963730853926) (lf 116560313417860)) (node (lf 1548475) (lf 8855220874082240544808) (lf 1548475) (lf 1548475)) (node (lf 50033349713947) (lf 141301337702408) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606779068) (lf 1044946171204288520) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270367) (lf 1117012562409111587) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 7600878309163263246382) (lf 1548449) (lf 1548449)) (node (lf 729121) (lf 1107974028549603342) (lf 729121) (lf 729121)) (node (lf 3277083) (lf 738668406630432782) (lf 3277083) (lf 3277083))) (node (node (lf 101716168335525) (lf 8043483061248158040088) (lf 101716168335525) (lf 101716168335525)) (node (lf 981897982156300482) (lf 9372080996614564446262) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1639378441600868396) (lf 1125990074983677985) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3244363) (lf 891797393312530454) (lf 3244363) (lf 3244363)))) (node (node (node (lf 43432789794827) (lf 684626310546522128) (lf 9003056027753991962650) (lf 43432789794827)) (node (lf 12685058213) (lf 7895963155152276619294) (lf 12685058213) (lf 12685058213)) (node (lf 14564368595) (lf 8855419056655101018196) (lf 14564368595) (lf 14564368595)) (node (lf 9150697582724241866934) (lf 747675606019325960) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 32437673631771) (lf 963865983540641827) (lf 1107976775717978150) (lf 32437673631771)) (node (lf 8389107771) (lf 7896107275837910876200) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 738678858970333196) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056893) (lf 6124958620587021942796) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681447600162) (lf 5829873768000938803216) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 21743960136) (lf 7896134300734210031662) (lf 21743960136) (lf 21743960136)) (node (lf 9445732885817342951584) (lf 127554154201110) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 9002704740385986658318) (lf 3211559) (lf 3211559))) (node (node (lf 1523884) (lf 7527109335172172431384) (lf 1523884) (lf 1523884)) (node (lf 121509793849485) (lf 9371909862027747311674) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 1107976778603741222) (lf 132506789224625) (lf 132506789224625)) (node (lf 3490145) (lf 945847186716147734) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 108862792384647) (lf 3244399) (lf 1099005860212703254) (lf 108862792384647)) (node (lf 12819226791) (lf 7822131141761518780444) (lf 12819226791) (lf 12819226791)) (node (lf 122609439694991) (lf 9298122893429356281928) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407239156768852) (lf 1157552661139882058) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1187857) (lf 711654505380560924) (lf 891802893421166628) (lf 1187857)) (node (lf 16577388711) (lf 9297996769550045495326) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 9298276025712291807322) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979451) (lf 909811792090447880) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 1080966172666970147) (lf 9224317903835385970762) (lf 1286173)) (node (lf 8523341883) (lf 9298140890235679752232) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 725164211931660302) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 7453223273088327909388) (lf 3449251) (lf 3449251))) (node (node (lf 1324087980348203042) (lf 7379508356586416799760) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8486430125394151096454) (lf 8855355988668131672116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1044923634571608090) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 7453376396575170412558) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42333143932939) (lf 3252619) (lf 9076536759274302636058) (lf 42333143932939)) (node (lf 11879702673) (lf 6863008536317934354460) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 9150539935839179931724) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513076) (lf 141302814310504) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14295474329) (lf 837756396002107422) (lf 9076843009546522525732) (lf 14295474329)) (node (lf 16711622839) (lf 8855419026968287068190) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 88520215609352) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 945847186716147720) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52231030431771) (lf 963883583041880142) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 9371864818334892130348) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 945833992576573454) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 9076689873965052117004) (lf 3490065) (lf 3490065))) (node (node (lf 26940786663461) (lf 9371864802941729341456) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766045382) (lf 9150512902146787754038) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835670185) (lf 909817295487451172) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260741) (lf 9224317870850037137422) (lf 3260741) (lf 3260741)))) (node (node (node (lf 918820095555379332) (lf 3309947) (lf 9224263834251578359834) (lf 918820095555379332)) (node (lf 16241868980) (lf 9298077833243826683932) (lf 16241868980) (lf 16241868980)) (node (lf 133605361377491) (lf 9298122896727891165262) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672215) (lf 693631310173929480) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447049751) (lf 810742494416699427) (lf 8560199068592405823526) (lf 47832447049751)) (node (lf 1564859) (lf 7379517376979811090472) (lf 1564859) (lf 1564859)) (node (lf 121510733439179) (lf 17247862792) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523833439) (lf 1126010965704917000) (lf 8523833439) (lf 8523833439))) (node (node (lf 1319071) (lf 1135039055815114787) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 9297996778346138517550) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 88521021014038) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 945833992576483342) (lf 3473693) (lf 3473693))) (node (node (lf 128104984289445) (lf 8043492068447412797464) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 8523751471) (lf 891803996489564198) (lf 8523751471) (lf 8523751471)) (node (lf 3195219) (lf 1125984577425457174) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9961593105863934074890) (lf 783705503086960656) (lf 1107970178648211482) (lf 9961593105863934074890)) (node (lf 16443154597) (lf 8043555122140730982430) (lf 16443154597) (lf 16443154597)) (node (lf 16443449557) (lf 9372026969911710318676) (lf 16443449557) (lf 16443449557)) (node (lf 66528440393833) (lf 1044913185854963720) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738724379) (lf 1135002771930857507) (lf 9224480013630762303526) (lf 50031738724379)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 747674512614801420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 639588120148426764) (lf 2105597) (lf 2105597))) (node (node (lf 99517145063557) (lf 8043483056850111528976) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468220762757857351) (lf 9298086850338686091310) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876163) (lf 134151224066070) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 7305649321597894688782) (lf 3424553) (lf 3424553))) (node (node (lf 59927477723173) (lf 9371846792941266337816) (lf 59927477723173) (lf 59927477723173)) (node (lf 990906280989769868) (lf 9371927876426256826426) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153054011328954544) (lf 909835987185123398) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3195235) (lf 1107976775717404694) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 17314365450) (lf 3178857) (lf 1098987168514752534) (lf 17314365450)) (node (lf 11879686285) (lf 8855401009271242670104) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 9150503904843137646664) (lf 5436465223) (lf 5436465223)) (node (lf 16846348531) (lf 1157552660871446598) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124972175) (lf 927820693310300176) (lf 7305658340891777351716) (lf 113810124972175)) (node (lf 1499191) (lf 8855220868584682405918) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 9298140915524447191126) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955257345633878072) (lf 84664140349448) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404369013426366930954) (lf 981883680853491747) (lf 9076707920249398837318) (lf 10404369013426366930954)) (node (lf 12685107357) (lf 8855364989270316662824) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 1157540562351046668) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 945832893064855564) (lf 3195139) (lf 3195139))) (node (node (lf 810742502202318980) (lf 7600770206279531741200) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118211393167559) (lf 8855401021365870575662) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 141304022384662) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 9002749776382260445198) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188989886728896521) (lf 3408241) (lf 137447141638166) (lf 1188989886728896521)) (node (lf 3288719401) (lf 9297870667660967264284) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 9150666034429723279432) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 134706483601589) (lf 1126010968322555978) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 82209907429036952849072140) (lf 918820090991108124) (lf 8560199067492894195748) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 9150485867354883948574) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270019068102) (lf 9372081028500401651824) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1702428837122097210) (lf 1107970178647539720) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10478164998020239958028) (lf 1080973869248479267) (lf 1107996566927278154) (lf 10478164998020239958028)) (node (lf 8523341871) (lf 9298275998224501112872) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 1157515273717448718) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 9076536751577721241612) (lf 3211529) (lf 3211529))) (node (node (lf 127005875314855) (lf 9150404794865009737744) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028807) (lf 9371927873127721943092) (lf 7047028807) (lf 7047028807)) (node (lf 1621361844068098120) (lf 1157559254988521498) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3350935) (lf 9076689875064563744782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887797121270329483274) (lf 3424633) (lf 8560036932408750424090) (lf 9887797121270329483274)) (node (lf 11879653521) (lf 7822257242551085383708) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 9298140910026889052236) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 141303619682412) (lf 2023543) (lf 2023543))) (node (node (lf 14295474309) (lf 981891931754414110) (lf 9076897052742051069988) (lf 14295474309)) (node (lf 16711622825) (lf 9298239963929923944478) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 90170758299656) (lf 14564368537) (lf 14564368537)) (node (lf 68727329235005) (lf 909835981346619400) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614550798350) (lf 1080980466318344227) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 9371909854331165917228) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1157552657113350158) (lf 17114587343) (lf 17114587343)) (node (lf 3326231) (lf 945832894810177548) (lf 3326231) (lf 3326231))) (node (node (lf 57727112241161) (lf 9372026932528314974224) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081278475) (lf 9150548930943806783542) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579047833768) (lf 1157552658589745188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227975) (lf 1107963581578444814) (lf 3227975) (lf 3227975)))) (node (node (node (lf 17043571204107) (lf 3359103) (lf 9076707896060143026202) (lf 17043571204107)) (node (lf 11363716799950966136868) (lf 9298140883638609985564) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970954113218) (lf 9371927887421373104206) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204310323415) (lf 76973061799944) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31337759301641) (lf 981879282806915107) (lf 945847188461338662) (lf 31337759301641)) (node (lf 2056379) (lf 9150404808059149271080) (lf 2056379) (lf 2056379)) (node (lf 138003676356819) (lf 137449758998536) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118619870) (lf 1126015363751493640) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 319523) (lf 1144050653250650147) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9371846805035894243374) (lf 1630403) (lf 1630403)) (node (lf 2105565) (lf 141298384551958) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 6051225688587089690638) (lf 3178789) (lf 3178789))) (node (node (lf 1044936279962468516) (lf 9371702677753190219800) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59929625469003) (lf 8043708259921224646714) (lf 59929625469003) (lf 59929625469003)) (node (lf 201218144714798) (lf 1157540564095877158) (lf 201218144714798) (lf 201218144714798)) (node (lf 3391829) (lf 1044925280483049494) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13020217476) (lf 3178861) (lf 1044946171204288534) (lf 13020217476)) (node (lf 846773498580074636) (lf 9372080980121890029592) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 8043708267617806041160) (lf 6375989319) (lf 6375989319)) (node (lf 2056435) (lf 1157559257941311558) (lf 2056435) (lf 2056435))) (node (node (lf 113811198697607) (lf 1116971880478433296) (lf 747687705345048612) (lf 113811198697607)) (node (lf 11437260579666835849238) (lf 7896026205547059920926) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 52232641372183) (lf 9372026971011221946454) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641238713) (lf 115454224023560) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120409073885339) (lf 981884780365135907) (lf 1044943972449714246) (lf 120409073885339)) (node (lf 16980091061) (lf 8043744278822639026216) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1157559254048997388) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 6125012663782550487052) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682631049348) (lf 6420223621556246741008) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118210990497927) (lf 9150666020136072118318) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1157516374034399258) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 7453232281387094294542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033271307) (lf 3178869) (lf 6125057707475405668378) (lf 5033271307)) (node (lf 3288702993) (lf 8043537106642709839900) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 9372081006510169096264) (lf 5436465225) (lf 5436465225)) (node (lf 136905641205941) (lf 115459526328402) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 114910844559503) (lf 1116978477548199964) (lf 9224281854147646013476) (lf 114910844559503)) (node (lf 8120639541) (lf 9371864810638310735902) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 141302814277665) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513306) (lf 909817289648668680) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 8117414157133615939724) (lf 981896874993221667) (lf 1099005860212736104) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 9371765739143089799212) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 1157516373229092878) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 7748380185467472363532) (lf 3293453) (lf 3293453))) (node (node (lf 127005875298439) (lf 8043618164838932889616) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047028745) (lf 7896107283534492270646) (lf 7047028745) (lf 7047028745)) (node (lf 128108608430249) (lf 1157562553523453978) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473729) (lf 909805197302775822) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112710479126669) (lf 3539321) (lf 9224119719063502241818) (lf 112710479126669)) (node (lf 12550856885) (lf 9150422815860589019164) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 9372026965513663807564) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 141304022384748) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 116558702772356) (lf 1144001175226703902) (lf 7748524314949199642662) (lf 116558702772356)) (node (lf 1414164371881811994) (lf 7600842277067709333544) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 67626206978123) (lf 111061479538696) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 1107994367903711240) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843104910) (lf 1117010363385823267) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105535) (lf 9372026947921477763116) (lf 2105535) (lf 2105535)) (node (lf 761945) (lf 141296774512654) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 1098955282677858316) (lf 3490073) (lf 3490073))) (node (node (lf 89464347826477860678582280) (lf 6862891440528599253016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360156401674) (lf 9150666024534118629430) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129722466349) (lf 1157559255659610148) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457353) (lf 9224480000436622770190) (lf 3457353) (lf 3457353)))) (node (node (node (lf 43432789811215) (lf 107212047671312) (lf 9076743924857162055706) (lf 43432789811215)) (node (lf 12416622757) (lf 9372080982320913285148) (lf 12416622757) (lf 12416622757)) (node (lf 7852466261) (lf 9298276019115222040654) (lf 7852466261) (lf 7852466261)) (node (lf 9372063017957968363734) (lf 78066802081800) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118759605141657) (lf 1144008871808172067) (lf 1044926380263669798) (lf 118759605141657)) (node (lf 4094124085) (lf 8855274917277769089064) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 88520081457164) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153061708849987774) (lf 639588114377064460) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10773132750418941878306) (lf 7526956208386795044880) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178126521466952) (lf 9150503890549486485550) (lf 178126521466952) (lf 178126521466952)) (node (lf 1777825) (lf 141300800765974) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 7748326143371455447054) (lf 3309861) (lf 3309861))) (node (node (lf 12483674284) (lf 7896026202248525037592) (lf 12483674284) (lf 12483674284)) (node (lf 6241755149) (lf 8043744288718243676218) (lf 6241755149) (lf 6241755149)) (node (lf 7584194641) (lf 141298385125414) (lf 7584194641) (lf 7584194641)) (node (lf 3408225) (lf 1125990074983677974) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 11208351879) (lf 3342701) (lf 1108000964973576214) (lf 11208351879)) (node (lf 11142112670088899641358) (lf 6862900449926877265948) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858267791) (lf 8043744296414825070664) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 1157562556476244038) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837190414786694) (lf 981868287690563608) (lf 7453376408669798318116) (lf 927837190414786694)) (node (lf 16577405111) (lf 8043618172535514284062) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415303) (lf 9150666044325327929434) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 738675003700232200) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 981886983952629915) (lf 1144021519950659638) (lf 9224471024023693590598) (lf 981886983952629915)) (node (lf 4228341815) (lf 9371909852132142661672) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 1157562552583929868) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 9224065668171392303116) (lf 3326211) (lf 3326211))) (node (node (lf 10846928735012546469922) (lf 7379472327789397770256) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127008023044231) (lf 9372080992216517935150) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 1157536165243994138) (lf 16577781927) (lf 16577781927)) (node (lf 3506485) (lf 9002758783581515202574) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155085) (lf 3342709) (lf 8560027925209495666714) (lf 1155085)) (node (lf 7583703057) (lf 6862972507520915324956) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 9298086866831360507980) (lf 7583965257) (lf 7583965257)) (node (lf 139104664330421) (lf 1157560358258262098) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 936845490254913678) (lf 783713199668355102) (lf 9224317882944665042980) (lf 936845490254913678)) (node (lf 12416639157) (lf 8043744273325080887326) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 141304022384673) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303523002) (lf 1125990074983677960) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 52228882915351) (lf 1144026463994478627) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 7822338316140471222316) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 909815644944941070) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 9224119711366920847372) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981128999046) (lf 7896125277042280857616) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906183) (lf 9371864823832450269238) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 1157516374705487908) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178821) (lf 945833994321805326) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112711552835717) (lf 3219847) (lf 891797395863027738) (lf 112711552835717)) (node (lf 12483739828) (lf 7896107269240841109532) (lf 12483739828) (lf 12483739828)) (node (lf 185823505580115) (lf 8043744299713359953998) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537855774774) (lf 1157562559697469558) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 30238650343447) (lf 981877083783626787) (lf 9076689888258703278118) (lf 30238650343447)) (node (lf 12685107355) (lf 9150368779262130241576) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694811) (lf 127554154201096) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609204125884) (lf 111057922768904) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270365) (lf 1135026961187029027) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 7896026214343152943150) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 1157560353694859278) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293467) (lf 747675606019391502) (lf 3293467) (lf 3293467))) (node (node (lf 128104447402149) (lf 6198817661073102192664) (lf 128104447402149) (lf 128104447402149)) (node (lf 113263389532354) (lf 8043681238323460374586) (lf 113263389532354) (lf 113263389532354)) (node (lf 1639371844329504812) (lf 1125990077601628196) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3293515) (lf 909811792090447894) (lf 3293515) (lf 3293515)))) (node (node (node (lf 43433863536651) (lf 702640709056036880) (lf 9076843004048964386842) (lf 43433863536651)) (node (lf 1548469) (lf 8043537107742221467678) (lf 1548469) (lf 1548469)) (node (lf 134705007206611) (lf 9298140914424935563348) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957162926262) (lf 891790796242665480) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50029859676187) (lf 981880382318559267) (lf 1125991174495895590) (lf 50029859676187)) (node (lf 4094074925) (lf 8043681228427855724584) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 1157515273583230988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 7453124193896525578252) (lf 1056889) (lf 1056889))) (node (node (lf 99517413531813) (lf 6862891436130552741904) (lf 99517413531813) (lf 99517413531813)) (node (lf 21743960140) (lf 8043708253324154880046) (lf 21743960140) (lf 21743960140)) (node (lf 2900002) (lf 141302814277654) (lf 2900002) (lf 2900002)) (node (lf 3309863) (lf 9076491716680959082510) (lf 3309863) (lf 3309863))) (node (node (lf 1523886) (lf 8043618169236979400728) (lf 1523886) (lf 1523886)) (node (lf 120960239378634) (lf 8855419042361449857082) (lf 120960239378634) (lf 120960239378634)) (node (lf 140753663492304) (lf 1157560355305472038) (lf 140753663492304) (lf 140753663492304)) (node (lf 3514795) (lf 1044926379994693654) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 22541666230281) (lf 3260783) (lf 1108013059601661974) (lf 22541666230281)) (node (lf 11745419407) (lf 7895918118056491204636) (lf 11745419407) (lf 11745419407)) (node (lf 122609439662223) (lf 9371909869724328706120) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407239156768820) (lf 111061479817290) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 9346855575561) (lf 878288799225069596) (lf 9002902910864219226148) (lf 9346855575561)) (node (lf 135802505322663) (lf 9371783745845017919518) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 9372063002007264231514) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 945840589646282760) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025421) (lf 1135009369000722467) (lf 1044946171472969802) (lf 33537051025421)) (node (lf 4228309039) (lf 9371927866530652176424) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 1157509776159227918) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 7748371178268217606156) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 7527082309176361648144) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 9371864822732938641460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 1157552657918656538) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473719) (lf 7748524301755060109326) (lf 3473719) (lf 3473719)))) (node (node (node (lf 24740957921293) (lf 3277175) (lf 9224110711864247484442) (lf 24740957921293)) (node (lf 16174686383) (lf 7379517370382741323804) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 9371900864724097204300) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618382004) (lf 1157559260223012968) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147957893) (lf 918821190502735902) (lf 9224416962136467374116) (lf 12147957893)) (node (lf 12416622761) (lf 9150566932148176764958) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 141296773742600) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019293) (lf 91266713174024) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 34636696838159) (lf 981897974504865827) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 7896134299634698403884) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 945844441963970574) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 8560199054298754662412) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174565) (lf 9371873810140984098832) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557846040777) (lf 9371873831031705026614) (lf 127557846040777) (lf 127557846040777)) (node (lf 9150666052579048063176) (lf 1157536165915082788) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293509) (lf 1044913186124136462) (lf 3293509) (lf 3293509)))) (node (node (node (lf 918828891648401540) (lf 3391869) (lf 7748542322750639390746) (lf 918828891648401540)) (node (lf 16241868982) (lf 9371864809538799108124) (lf 16241868982) (lf 16241868982)) (node (lf 8929206034056162730178) (lf 9371909873022863589454) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204444672183) (lf 738667307118723080) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047977422454807) (lf 918828887084204067) (lf 909818391442309158) (lf 1252047977422454807)) (node (lf 12819325083) (lf 7600878305864728363048) (lf 12819325083) (lf 12819325083)) (node (lf 138003542139091) (lf 134151224066056) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523833407) (lf 1044950569250865160) (lf 8523833407) (lf 8523833407))) (node (node (lf 1319069) (lf 1135039060579942512) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 9371783754641110941742) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 141297579147286) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 78072573509646) (lf 3490077) (lf 3490077))) (node (node (lf 128105521160357) (lf 6420223625954293252120) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448843) (lf 8855355991966666555450) (lf 5436448843) (lf 5436448843)) (node (lf 7583948847) (lf 1157533967026012198) (lf 7583948847) (lf 7583948847)) (node (lf 3227987) (lf 747687700647411734) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9961593105864873598986) (lf 810727101253836816) (lf 1125984577426128922) (lf 9961593105864873598986)) (node (lf 2007221) (lf 9371720695450234617886) (lf 2007221) (lf 2007221)) (node (lf 16443482325) (lf 9372062998708729348180) (lf 16443482325) (lf 16443482325)) (node (lf 66528440393817) (lf 78072573444104) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 32437673615371) (lf 1144009971319816227) (lf 7748542346939895201862) (lf 32437673615371)) (node (lf 8389107757) (lf 8855355982071061905448) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 891801246301208588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105593) (lf 9076437672385918910476) (lf 2105593) (lf 2105593))) (node (node (lf 125906229469349) (lf 6198817656675055681552) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468220762757857351) (lf 9371873826633658515502) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990887) (lf 141303619682326) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 7453223274187839537166) (lf 3457321) (lf 3457321))) (node (node (lf 59926403915789) (lf 8043699234030272217112) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960038027404) (lf 9150666026733141884986) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577896691) (lf 1157536168196784198) (lf 16577896691) (lf 16577896691)) (node (lf 3228003) (lf 1125991174495322134) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 1106053) (lf 3211625) (lf 1107994367903711254) (lf 1106053)) (node (lf 12684992677) (lf 9371909843336049639448) (lf 12684992677) (lf 12684992677)) (node (lf 5302214727) (lf 9298077857433082495048) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 108862456561734) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198713999) (lf 963849490866135056) (lf 7453232293481722200100) (lf 113811198713999)) (node (lf 31339772698647) (lf 9371729702649489375262) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003847) (lf 9371927891819419615318) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554793) (lf 90162369576968) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404369013426501148682) (lf 1135006070465789987) (lf 9224281872839343685702) (lf 10404369013426501148682)) (node (lf 16980091067) (lf 9150512894450206359592) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 1044923633632083980) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 76973061881868) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682631073957) (lf 7895918111459421437968) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127007486189767) (lf 9150548926545760272430) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241445) (lf 738678859909857306) (lf 15638241445) (lf 15638241445)) (node (lf 3359023) (lf 9076536752677232869390) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188989886728962057) (lf 3441009) (lf 1108019656671526934) (lf 1188989886728962057)) (node (lf 3288719377) (lf 9371657643955939688476) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 9298239987019668127816) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028053) (lf 1157562556744679498) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072136) (lf 981870486713819164) (lf 909817291930681380) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 8043699237328807100446) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101254) (lf 9372081032898448162936) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1702429936633724986) (lf 1125984577425457160) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10537361549) (lf 1117002666804314147) (lf 1044950569519480914) (lf 10537361549)) (node (lf 8523341855) (lf 9372062974519473537064) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 747675606019481614) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 9224110704167666089996) (lf 3326217) (lf 3326217))) (node (node (lf 127004935774343) (lf 9371765723749927010320) (lf 127004935774343) (lf 127004935774343)) (node (lf 4899528713) (lf 9372026952319524274228) (lf 4899528713) (lf 4899528713)) (node (lf 1621361844068098088) (lf 1107974029354909722) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375425) (lf 9224263827654508593166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95117487743109) (lf 3449251) (lf 747682207786909722) (lf 95117487743109)) (node (lf 16174686377) (lf 7896044218846057807900) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 9371927886321861476428) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 135250735710316) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295670941) (lf 1080950779503992862) (lf 9224471005331995918372) (lf 14295670941)) (node (lf 16711622809) (lf 9372026940224896368670) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 91270269943816) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419772) (lf 945864778902454280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550765582) (lf 1144030862041055267) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 8855419034664868462636) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 78072573599758) (lf 14966972575) (lf 14966972575)) (node (lf 3408153) (lf 9002956940865608237068) (lf 3408153) (lf 3408153))) (node (node (lf 57727112224777) (lf 9298275985030361579536) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360290627659) (lf 9371909859828724056118) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052578913616040) (lf 90170758889508) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260743) (lf 1125977980356362254) (lf 3260743) (lf 3260743)))) (node (node (node (lf 25839664226315) (lf 3383707) (lf 9224281848650087874586) (lf 25839664226315)) (node (lf 1387172460931514421) (lf 9371927859933582409756) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1744981) (lf 9150666037728258162766) (lf 1744981) (lf 1744981)) (node (lf 140204310323383) (lf 1098955282677071880) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573028833030774806) (lf 1080958476085461027) (lf 9002956955159259398182) (lf 10330573028833030774806)) (node (lf 16845856923) (lf 9371765736944066543656) (lf 16845856923) (lf 16845856923)) (node (lf 122610245066907) (lf 141304022384648) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061709118619838) (lf 127550597431304) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1351717) (lf 1144052852273938467) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7600977388355065577518) (lf 1663171) (lf 1663171)) (node (lf 1810593) (lf 108862456250390) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 6125012664882062114830) (lf 3195173) (lf 3195173))) (node (node (lf 1044936280432255142) (lf 7527046284777389129752) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 59928551710733) (lf 9298086856935755857978) (lf 59928551710733) (lf 59928551710733)) (node (lf 201219084238894) (lf 1044926383820439590) (lf 201219084238894) (lf 201219084238894)) (node (lf 3490139) (lf 90167201529878) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1155205) (lf 3195245) (lf 1107996566926999574) (lf 1155205)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 8855365006862502707272) (lf 5302181903) (lf 5302181903)) (node (lf 1990867) (lf 1107994370789785670) (lf 1990867) (lf 1990867))) (node (node (lf 113811198828687) (lf 1134986279256350736) (lf 9002758795676143108132) (lf 113811198828687)) (node (lf 11437512784544570728486) (lf 8043600158137004769310) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426780905495) (lf 9298276023513268551766) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360888) (lf 7247937544) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073901723) (lf 1116992771199516707) (lf 1098987168515063878) (lf 120409073901723)) (node (lf 12684992669) (lf 8855401018067335692328) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1107974028415385612) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 7453178237092054122508) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 9298239972726016966702) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 891801247240732698) (lf 15638257863) (lf 15638257863)) (node (lf 3506479) (lf 7748380186566983991310) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1812062219) (lf 3228021) (lf 7305649328194964455450) (lf 1812062219)) (node (lf 7583703085) (lf 7379472334386467536924) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 7822347340931912024140) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 141301337915474) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114910844559501) (lf 1134992876326117404) (lf 8560235096289913225252) (lf 114910844559501)) (node (lf 3825541145) (lf 8855364983772758523934) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 17247862817) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513274) (lf 945846087204503560) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1302559) (lf 1080976068271767587) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 8043618180232095678508) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 891801246435426318) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 747674511205515276) (lf 3211535) (lf 3211535))) (node (node (lf 819750800968704134) (lf 7527172381168909221904) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729796874249) (lf 8855337975369133785142) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 747687700647411745) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506497) (lf 9002920913168100835342) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552868493) (lf 3162491) (lf 7453376403172240179226) (lf 112711552868493)) (node (lf 16308953269) (lf 9297996768450533867548) (lf 16308953269) (lf 16308953269)) (node (lf 50033618231379) (lf 9298276018015710412876) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537923154006) (lf 1157560360539963508) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 116560313417880) (lf 918826688060915747) (lf 8560181054193896308774) (lf 116560313417880)) (node (lf 1414197357364871227) (lf 7895990182247599030312) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626341195803) (lf 141300800765960) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606975676) (lf 1126008766681628680) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 999903581619609742) (lf 1144031961552699427) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548473) (lf 9372080991117006307372) (lf 1548473) (lf 1548473)) (node (lf 761937) (lf 1098966829294845966) (lf 761937) (lf 761937)) (node (lf 3195163) (lf 1107962482066817036) (lf 3195163) (lf 3195163))) (node (node (lf 89464347826477860678565896) (lf 7379400274593406222360) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486237360290619402) (lf 9372026953419035902006) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68726792233005) (lf 1107975679092113444) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162443) (lf 738675003700232214) (lf 3162443) (lf 3162443)))) (node (node (node (lf 43433863553039) (lf 107212852977692) (lf 9224317877447106904090) (lf 43433863553039)) (node (lf 1515701) (lf 6715371534432717832222) (lf 1515701) (lf 1515701)) (node (lf 7852499029) (lf 9372062995410194464846) (lf 7852499029) (lf 7852499029)) (node (lf 9372063017957968363702) (lf 693632409685573640) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269787) (lf 918829986595848227) (lf 9224416963235979001894) (lf 1269787)) (node (lf 4094124077) (lf 9150422822457658785832) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 725164211797442572) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 5682236762817187397644) (lf 2105473) (lf 2105473))) (node (node (lf 1315075283132653602) (lf 7895891089861657165840) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 178126521466952) (lf 9298077843139431333934) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105553) (lf 115459526115350) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 8559982882616152113166) (lf 3326245) (lf 3326245))) (node (node (lf 12483674284) (lf 9371765728147973521432) (lf 12483674284) (lf 12483674284)) (node (lf 7315496973) (lf 9150548933142830039098) (lf 7315496973) (lf 7315496973)) (node (lf 7584194609) (lf 1098969579348983846) (lf 7584194609) (lf 7584194609)) (node (lf 3440993) (lf 891803990382395414) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 13355835527) (lf 3162479) (lf 1126015363751493654) (lf 13355835527)) (node (lf 11879702695) (lf 7379409283991684235292) (lf 11879702695) (lf 11879702695)) (node (lf 122609439695047) (lf 8855401035659521736776) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 945866983227408458) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354318991) (lf 1134990677302861848) (lf 7748524313849688014884) (lf 927837191354318991)) (node (lf 12819292327) (lf 8855274911780210950174) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631495) (lf 9298239996915272777818) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 747682203089190920) (lf 2056315) (lf 2056315))) (node (node (lf 119859250954395) (lf 981886979388424227) (lf 9224480031222948347974) (lf 119859250954395)) (node (lf 4228341807) (lf 8855419032465845207080) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 88520215674894) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 6125057699778824273932) (lf 3350935) (lf 3350935))) (node (node (lf 1324083581899038754) (lf 8855220860888101011472) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8486466157489772093634) (lf 9371765743541136310324) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 945844442769276954) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 9076545759876487626766) (lf 3359031) (lf 3359031)))) (node (node (node (lf 15944059559947) (lf 3211639) (lf 738675008532152346) (lf 15944059559947)) (node (lf 11879702701) (lf 7379481341585722294300) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 8043735291414593568844) (lf 7583965201) (lf 7583965201)) (node (lf 134705544077493) (lf 1126015366369067090) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 936845490254913676) (lf 810734797835231262) (lf 1044925280752042020) (lf 936845490254913676)) (node (lf 12416639145) (lf 8855401012569777553438) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 88520081375240) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 891803990382395400) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 1144026468625399884) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 8043699245025388494892) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 909805198712061966) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 7453376395475658784780) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981531652230) (lf 8043699229632225706000) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044953874766045382) (lf 7896134305132256542774) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136905372803241) (lf 891802896977936420) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195205) (lf 9002956941965119864846) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552966797) (lf 3244411) (lf 9002902905366661087258) (lf 112711552966797)) (node (lf 133053390700724) (lf 8043681221830785957916) (lf 133053390700724) (lf 133053390700724)) (node (lf 185823505596499) (lf 8855401038958056620110) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672243) (lf 639588113840177160) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47830836387863) (lf 1116985074618007587) (lf 9224263840848648126502) (lf 47830836387863)) (node (lf 16845873339) (lf 9297942731852075089960) (lf 16845873339) (lf 16845873339)) (node (lf 67626072629275) (lf 141302814277640) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 1098989367538040840) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 1144034160575987747) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 9150404811357684154414) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 1125988427059118094) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 891790796242731022) (lf 3375389) (lf 3375389))) (node (node (lf 128104984289447) (lf 6862900447727854010392) (lf 128104984289447) (lf 128104984289447)) (node (lf 119860459299010) (lf 8855337977568157040698) (lf 119860459299010) (lf 119860459299010)) (node (lf 1639378441399271468) (lf 1125990075454144548) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342667) (lf 945840589646282774) (lf 3342667) (lf 3342667)))) (node (node (node (lf 43433863667727) (lf 711647908310794256) (lf 9224416956638909235226) (lf 43433863667727)) (node (lf 16443220149) (lf 6862963501421172195358) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 9150666041026793046100) (lf 14832804051) (lf 14832804051)) (node (lf 9372058511608756486326) (lf 909805195020582920) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 32437539397643) (lf 1080959575597105187) (lf 9076897053841562697766) (lf 32437539397643)) (node (lf 4094074909) (lf 8855337967672552390696) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 747674506507853836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056881) (lf 7748272099076415275020) (lf 1056881) (lf 1056881))) (node (node (lf 95119098552453) (lf 7379400270195359711248) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 8855364992568851546158) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 10805411862) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 9224065669270903930894) (lf 3326247) (lf 3326247))) (node (node (lf 1417261) (lf 7896107267041817853976) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 9150566947541339553850) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753663492272) (lf 1125991177113255974) (lf 140753663492272) (lf 140753663492272)) (node (lf 3539297) (lf 91266713174038) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 40133852274697) (lf 3285391) (lf 1126027458379579414) (lf 40133852274697)) (node (lf 12819226767) (lf 8043492070646436053020) (lf 12819226767) (lf 12819226767)) (node (lf 999913480378728646) (lf 8855419050058031251528) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1675405039931916340) (lf 141300801044554) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175854093) (lf 774704900767768604) (lf 9076689887159191650340) (lf 26939175854093)) (node (lf 1107989974287311014) (lf 7600959365160463040542) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571270) (lf 9372081016405773746266) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 1044919782924828680) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069837) (lf 1144016568389681187) (lf 9076843030437243453514) (lf 51129237069837)) (node (lf 4228309023) (lf 9150666016837537234984) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 738668406630522894) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 8560027917512914272268) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 7379517363785671557136) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 8855392017465150701620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 88521021685786) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 8560181040999756775438) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143965709) (lf 3309943) (lf 7305658335394219212826) (lf 42333143965709)) (node (lf 11879686313) (lf 8043600157037493141532) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 8855401037858544992332) (lf 14027448465) (lf 14027448465)) (node (lf 9150688575524852891828) (lf 1157560359734657128) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295441541) (lf 927828389891694622) (lf 1098968476817391652) (lf 14295441541)) (node (lf 12416622745) (lf 9298140884738121613342) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 10804707336) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019261) (lf 1098969576328445960) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52228882882575) (lf 1080977167783411747) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 9371873825534146887724) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 945833995731091470) (lf 14967038159) (lf 14967038159)) (node (lf 3227927) (lf 909804097791148044) (lf 3227927) (lf 3227927))) (node (node (lf 22542605918217) (lf 9371909838938003128336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 945846092506480676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 9076842997451894620174) (lf 3342661) (lf 3342661)))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 8560199061995336056858) (lf 918828892453732493)) (node (lf 1482805) (lf 9371873816738053865500) (lf 1482805) (lf 1482805)) (node (lf 981902380739748034) (lf 8855419053356566134862) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905775308983) (lf 891789696731021320) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047979033067543) (lf 927836086473162787) (lf 9002920926362240368678) (lf 1252047979033067543)) (node (lf 12819325083) (lf 7896026211044618059816) (lf 12819325083) (lf 12819325083)) (node (lf 121510733439131) (lf 141303619682312) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800671) (lf 115455969345544) (lf 8523800671) (lf 8523800671))) (node (node (lf 1319065) (lf 1144046255204073507) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 7600959373956556062766) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 90170758299670) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 1098956382188781582) (lf 3359007) (lf 3359007))) (node (node (lf 828759099802173604) (lf 6715371531134182948888) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 59928820162635) (lf 9298077849736501100602) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523472943) (lf 909818394999078950) (lf 8523472943) (lf 8523472943)) (node (lf 3277139) (lf 891802890870751254) (lf 3277139) (lf 3277139)))) (node (node (node (lf 87420906365063) (lf 837748699420712976) (lf 9076897047244492931098) (lf 87420906365063)) (node (lf 12416622757) (lf 7379481342685233922078) (lf 12416622757) (lf 12416622757)) (node (lf 1098999269854716114) (lf 9372081013107238862932) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393785) (lf 1098956382188716040) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50029859659787) (lf 900818886352863267) (lf 8560199086184591867974) (lf 50029859659787)) (node (lf 8389107741) (lf 9298077839840896450600) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 909815644810723340) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 9224011624975863758860) (lf 2105585) (lf 2105585))) (node (node (lf 125905424130181) (lf 6346391609265000529936) (lf 125905424130181) (lf 125905424130181)) (node (lf 179225630408775) (lf 9150539919346505515054) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892547) (lf 135250735710230) (lf 1892547) (lf 1892547)) (node (lf 3506473) (lf 7748371179367729233934) (lf 3506473) (lf 3506473))) (node (node (lf 11068316686594672459788) (lf 9298077831044803428376) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120960239378572) (lf 9298239979323086733370) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846332147) (lf 945864784204152902) (lf 16846332147) (lf 16846332147)) (node (lf 3260771) (lf 909835981346619414) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 1597573) (lf 3309929) (lf 1126008766681628694) (lf 1597573)) (node (lf 11611185293) (lf 9372026936926361485336) (lf 11611185293) (lf 11611185293)) (node (lf 43435743043599) (lf 9371864833728054919240) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023667) (lf 141300532609094) (lf 2023667) (lf 2023667))) (node (node (lf 96217938911367) (lf 981863889644052496) (lf 7748380198661611896868) (lf 96217938911367)) (node (lf 34638307581975) (lf 8043591150937750011934) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 9150666042126304673878) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 91262015422472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008792731) (lf 1144013269854748707) (lf 9076743949046417866822) (lf 102815008792731)) (node (lf 12685058221) (lf 9371873823335123632168) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1157552656979132428) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 1098955282677153804) (lf 3227907) (lf 3227907))) (node (node (lf 1026915284316102788) (lf 8043492064049366286352) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 113812943986823) (lf 9371909855430677545006) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547813) (lf 738675009941438490) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 9224110705267177717774) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1126034055449444374) (lf 1006739467)) (node (lf 7583703087) (lf 6862945485923151052828) (lf 7583703087) (lf 7583703087)) (node (lf 999912930287337614) (lf 9372026963314640552008) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028021) (lf 1044950573076250706) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849055752) (lf 981891931620196380) (lf 9002920925262728740900) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 8855355976573503766558) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 10805583894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067032763) (lf 747687700647411720) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12684861595) (lf 1135017065582231587) (lf 1098993765584830546) (lf 12684861595)) (node (lf 12819325111) (lf 9372080988917983051816) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 747686058359308302) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 7305658327697637818380) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 7379535378184181071888) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 9372080995515052818484) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551554600) (lf 1157560354500165658) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408193) (lf 7748542316153569624078) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112709673787525) (lf 3473785) (lf 9002758790178584969242) (lf 112709673787525)) (node (lf 16174686353) (lf 8043618171436002656284) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 9150666036628746534988) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 141303753916524) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670917) (lf 1116979577059827742) (lf 9224480012531250675748) (lf 14295670917)) (node (lf 1531963) (lf 9372080983420424912926) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 108862456250376) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 1044943972181000200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771900802187406) (lf 981902372551442467) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564849) (lf 9298140892434703007788) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 88520216379406) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 1044912086612508684) (lf 3424537) (lf 3424537))) (node (node (lf 89462576903014139050622984) (lf 9372080975723843518480) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12175256455500821782538) (lf 8855419040162426601526) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 68727060930637) (lf 141298250907684) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 9076897040647423164430) (lf 3293511) (lf 3293511)))) (node (node (node (lf 43431850270731) (lf 3506559) (lf 8560235090792355086362) (lf 43431850270731)) (node (lf 1387172460663054372) (lf 9298239962830412316700) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 5973385299) (lf 9298239990318203011150) (lf 5973385299) (lf 5973385299)) (node (lf 140204310192311) (lf 1107962482066030600) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107210760) (lf 1116987273641295907) (lf 9076743931454231822374) (lf 84628054252200188107210760)) (node (lf 16845856923) (lf 7379535391378320605224) (lf 16845856923) (lf 16845856923)) (node (lf 122610245001371) (lf 725157614727577612) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099733975230) (lf 134148204101640) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078370853) (lf 1144052856904466556) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8043699246124900122670) (lf 1728707) (lf 1728707)) (node (lf 1777873) (lf 141300532297750) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 7305604285601620901902) (lf 3227941) (lf 3227941))) (node (node (lf 1044936280432255140) (lf 7379481339386699038744) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7315529805) (lf 9371873833230728282170) (lf 7315529805) (lf 7315529805)) (node (lf 1974385) (lf 1157552658723962918) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 1098968476816801814) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 11074117765) (lf 3244397) (lf 1126010965704917014) (lf 11074117765)) (node (lf 4228243495) (lf 6641539521041959993372) (lf 4228243495) (lf 4228243495)) (node (lf 114912858300615) (lf 9150512912042392404040) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 1157560357452955718) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908614) (lf 1143993478645309456) (lf 9076545771971115532324) (lf 783713206245908614)) (node (lf 93696104730989123407757334) (lf 9150404802561591132190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 9372062999808240975958) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 135247849242632) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102265185861787) (lf 1135007169977434147) (lf 1126008766681940038) (lf 102265185861787)) (node (lf 16980091053) (lf 9150548923247225389096) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1157560353560641548) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 693631315676971020) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 7527028265980833103888) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 9298276001523035996206) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 1157533966220705818) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 8560036925811680657422) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5033287691) (lf 3277173) (lf 7453223280784909303834) (lf 5033287691)) (node (lf 3288670225) (lf 7527046286976412385308) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 8855365009061525962828) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461525) (lf 1098993768604794962) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 792721505079378060) (lf 1144000075715076124) (lf 945846088949710884) (lf 792721505079378060)) (node (lf 8120639529) (lf 9371873817837565493278) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 141303619682337) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 1044925280483049480) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 17044242358287) (lf 1117004865827602467) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 1157533965415399438) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 9002758782482003574796) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981531660455) (lf 7896107262643771342864) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99135754527527676485877768) (lf 9150485880549023481910) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899561) (lf 747687708901818404) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522881) (lf 9076707889463073259534) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293049477) (lf 3187075) (lf 7748524308352129875994) (lf 95118293049477)) (node (lf 16308986037) (lf 9371783744745506291740) (lf 16308986037) (lf 16308986037)) (node (lf 1522266157846528083) (lf 9372062994310682837068) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537923153974) (lf 1157562559563251828) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 116560313385092) (lf 954855485616750627) (lf 891803992932794406) (lf 116560313385092)) (node (lf 11585104751533025091610) (lf 8043564134837543878696) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694859) (lf 115459526115336) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 945866977925742600) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 1080983764853276707) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 7600869301964008489006) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 1157559254183215118) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 1125976880844734476) (lf 3244315) (lf 3244315))) (node (node (lf 97318121824421) (lf 7526974227183351070744) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 9372062982216054931510) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868428) (lf 1157560355171254308) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3195211) (lf 747682203089190934) (lf 3195211) (lf 3195211)))) (node (node (node (lf 25840603750411) (lf 112163272884259) (lf 1044919783193903130) (lf 25840603750411)) (node (lf 16443187381) (lf 7379454321087469649950) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230546) (lf 9372081009808703979598) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372063017957968232630) (lf 738668406630367240) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 17044376608779) (lf 927837185984806947) (lf 1098969576329019430) (lf 17044376608779)) (node (lf 4094124061) (lf 7600959370658021179432) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 1157509776025010188) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056895) (lf 6051171644292049518604) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681179164706) (lf 9371630615761105649680) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 21743894600) (lf 9371864819434403758126) (lf 21743894600) (lf 21743894600)) (node (lf 1712289) (lf 141301337702422) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 693632415188598798) (lf 3162407) (lf 3162407))) (node (node (lf 1425580) (lf 7379535382582227583000) (lf 1425580) (lf 1425580)) (node (lf 114912724082829) (lf 9298122885732774887482) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279994892218925104) (lf 1157559255793827878) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3473761) (lf 909818389160312854) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 13356032135) (lf 3211631) (lf 127550597431318) (lf 13356032135)) (node (lf 11879702671) (lf 7526983236581629083676) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 9150548940839411433544) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 1157540566511796298) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837191354310790) (lf 1143997876691820568) (lf 8560181053094384680996) (lf 927837191354310790)) (node (lf 16577454263) (lf 9150422816960100646942) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068499) (lf 9372026973210245202010) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 891797393312530440) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119859250970779) (lf 981891933633462330) (lf 9076743951245441122378) (lf 119859250970779)) (node (lf 4228341791) (lf 9150566937645734903848) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 141296773808142) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 7305649320498383061004) (lf 3416479) (lf 3416479))) (node (node (lf 1324087979945549858) (lf 9371729694952907980816) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7896134315035445444742) (lf 8043618184630142189620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108013067185733798) (lf 1157540563290570778) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408183) (lf 9224119712466432475150) (lf 3408183) (lf 3408183)))) (node (node (node (lf 42332338626571) (lf 3228023) (lf 9002749782979330211866) (lf 42332338626571)) (node (lf 11879702697) (lf 8043591149838238384156) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 8855392030659290234956) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618513108) (lf 1157562557281550418) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12147990681) (lf 819741997224189982) (lf 9003056033251550101540) (lf 12147990681)) (node (lf 12416639129) (lf 9371909846634584522782) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 141296639508488) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084845) (lf 909818389160312840) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52228882915343) (lf 963883575726948387) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 9298077842039919706156) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 1157536164438687758) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 891789699281633292) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 9298077826646756917264) (lf 1384489) (lf 1384489)) (node (lf 118761216090310) (lf 8855364996966898057270) (lf 118761216090310) (lf 118761216090310)) (node (lf 132506789159081) (lf 1157533966891794468) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227973) (lf 9076743918260092289038) (lf 3227973) (lf 3227973)))) (node (node (node (lf 774704907479523460) (lf 3277179) (lf 9076689881661633511450) (lf 774704907479523460)) (node (lf 16241836212) (lf 8855355975473992138780) (lf 16241836212) (lf 16241836212)) (node (lf 120410953392339) (lf 9150548944137946316878) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538391) (lf 76967290437640) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447000599) (lf 1144006672784883747) (lf 7748542329347709157414) (lf 47832447000599)) (node (lf 12685107355) (lf 9371729708147047514152) (lf 12685107355) (lf 12685107355)) (node (lf 104576584825608357357961290) (lf 10805411848) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523833463) (lf 1107996566926999560) (lf 8523833463) (lf 8523833463))) (node (node (lf 270353) (lf 1117024657037197347) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 8043618181331607306286) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 1157562552718147598) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 909805195020648462) (lf 3391773) (lf 3391773))) (node (node (lf 128105521160359) (lf 7379409281792660979736) (lf 128105521160359) (lf 128105521160359)) (node (lf 119860593516738) (lf 9150485882748046737466) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523751503) (lf 1157562554194542628) (lf 8523751503) (lf 8523751503)) (node (lf 3162451) (lf 1044919782924828694) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9961593097067841052682) (lf 774698303698001936) (lf 1098962979259252762) (lf 9961593097067841052682)) (node (lf 1482917) (lf 7527046288075924013086) (lf 1482917) (lf 1482917)) (node (lf 16443416787) (lf 9298239993616737894484) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 945833992576417800) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442059) (lf 1116988373152940067) (lf 9224471006431507546150) (lf 50029725442059)) (node (lf 8389107765) (lf 9298059825442386935848) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 747686058225090572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105599) (lf 8559928838321111941132) (lf 2105599) (lf 2105599))) (node (node (lf 125905692598437) (lf 7526974222785304559632) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 9150512897748741242926) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 17247862806) (lf 1990885) (lf 1990885)) (node (lf 3375401) (lf 6125057700878335901710) (lf 3375401) (lf 3375401))) (node (node (lf 59926672416805) (lf 8043681219631762702360) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362968260748) (lf 9298140900131284402234) (lf 114362968260748) (lf 114362968260748)) (node (lf 140753663295664) (lf 1157562554328760358) (lf 140753663295664) (lf 140753663295664)) (node (lf 3162467) (lf 1098969576328445974) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 40134926016521) (lf 3309935) (lf 134148204101654) (lf 40134926016521)) (node (lf 855780697969049742) (lf 8855148809891132719132) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8191291231262545068174) (lf 9150566955237920948296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407238955171892) (lf 1157559258209747018) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 44531361882121) (lf 810733698323603484) (lf 9224263839749136498724) (lf 44531361882121)) (node (lf 1515577) (lf 7896107270340352737310) (lf 1515577) (lf 1515577)) (node (lf 999917878962176198) (lf 9298276037806919712880) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1702429936701104218) (lf 84669643309064) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10478164998020239958042) (lf 918844280247222307) (lf 9224416983027188301898) (lf 10478164998020239958042)) (node (lf 8523341879) (lf 9298239969427482083368) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 738678859104550926) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 738667311950757900) (lf 3547567) (lf 3547567))) (node (node (lf 127005338443943) (lf 7527091316375616405520) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 8855419039062914973748) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 141297579819034) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391803) (lf 891790798793261070) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217707533) (lf 3375481) (lf 7453232287984164061210) (lf 42334217707533)) (node (lf 11879686289) (lf 9371765730346996776988) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 9298122895628379537484) (lf 14027432137) (lf 14027432137)) (node (lf 9298262528114529304756) (lf 1126027460996972648) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295670937) (lf 963857187447529502) (lf 1107975676206350372) (lf 14295670937)) (node (lf 16711622837) (lf 9371927861033094037534) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 17247158280) (lf 14564368585) (lf 14564368585)) (node (lf 68727329366109) (lf 1107976775717404680) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52231030431767) (lf 1135020364117164067) (lf 52231030431767) (lf 52231030431767)) (node (lf 499761) (lf 8043735273822407524396) (lf 499761) (lf 499761)) (node (lf 17114587351) (lf 1157540562485264398) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 9076707888363561631756) (lf 3277079) (lf 3277079))) (node (node (lf 57727112241189) (lf 9371927853336512643088) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 8043744286519220420662) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855486620552901755048) (lf 1157540563961659428) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 9224416950041839468558) (lf 3162439) (lf 3162439)))) (node (node (node (lf 918828892453707908) (lf 3506557) (lf 909811794372542490) (lf 918828892453707908)) (node (lf 64325255864357) (lf 8855419025868775440412) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771796639938) (lf 9150566958536455831630) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204310421719) (lf 909804095508938760) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1252047979033116695) (lf 954857684640038947) (lf 9076707902657212792870) (lf 1252047979033116695)) (node (lf 16845889723) (lf 8043600163634562908200) (lf 16845889723) (lf 16845889723)) (node (lf 121510733373595) (lf 135250735710216) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800639) (lf 1098993765584617480) (lf 8523800639) (lf 8523800639))) (node (node (lf 1319057) (lf 1144046259834699888) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 8855337970971087274030) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 90168610816022) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 1107963581577740302) (lf 3490079) (lf 3490079))) (node (node (lf 8560118009301034123428) (lf 7379454317788934766616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7315497035) (lf 9371864826031473524794) (lf 7315497035) (lf 7315497035)) (node (lf 201219084517454) (lf 1157536166049300518) (lf 201219084517454) (lf 201219084517454)) (node (lf 3293523) (lf 909817289648668694) (lf 3293523) (lf 3293523)))) (node (node (node (lf 96216999387271) (lf 900799095143424016) (lf 9224470999834437779482) (lf 96216999387271)) (node (lf 12685058213) (lf 7600842271570151194654) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 1107963581577674760) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738740763) (lf 918833285130780707) (lf 909835983628353606) (lf 50031738740763)) (node (lf 12685107381) (lf 9371864816135868874792) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 1157536164304470028) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 738667307118805004) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 7379409277394614468624) (lf 99517413499013) (lf 99517413499013)) (node (lf 179226167279687) (lf 9298113871936450363438) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990851) (lf 141303753916438) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 8560027918612425900046) (lf 3375405) (lf 3375405))) (node (node (lf 90673421238059478307602444) (lf 9371864807339775852568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 9372080998813587701818) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1157540566243360838) (lf 16443662547) (lf 16443662547)) (node (lf 3309923) (lf 945864778902454294) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p38950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc02980550b3228fc95792a90c262e54909926ea55f1bdc37d8bcf122612a45e292ad8716002a954c6f90dee2f4417e850f0dfa2f3421a823302ae1bec5e786ed06be4aa2955c6f90dee2f4417e850f0dfa2f3421a823302ae1bec5e786ed06be184425692a98d06210442187170e321d5c39a87ed0242028c2a980ed026e01849338a90a54f16641dd52a58dee244c00551b3814e1cd438c874701d104fe37c86f717a21bb42ad835f0696143c17e855302420d0409f80ed23654a8e37b86fd179a1be45e8856d0ac633642e485c716562ecc1fe8033009a01544d28a3f02ae08cc28782fd252e1ccc38b875702454a8637b86fb179e15a41ac929f8562481c4f65297806601344d28157252d4a761bf929b86e24a668aa87bea52f10d4053529589aa385a949c233086a17ba948c2fd0a1e1a0c365928f90824a3642e885aa51315b41af835d25114a2e8c185bca513013405a47e38c2212b4283868308df11bc3f18840a50f1dac3ddc7e70f754a161b792838ae61ecc940c84f0fed49fe8be820aa4fb182c172825aa4f715dc12d5279805e0f2293bc4051c2545ae2c3860122d549d622a87dd80061f7440e870aa4e715b42b483ba8e43213c3905271a32606624f5ce071bd60d741ac8353069601fc6bb8cd9243e15a42ad83590696190c2468289094a0a744f58199134200748e8c77523a20dfa937c23d02e607721cec363073949b621f83b6a4d7491c09152698ab61092933c34b0ab6052a932c30d03e1498e2a986e124761fa2930c78f04d10c0e0ad8303064e0d82928c32f0336494292fc585031149760e8821e8bf31bf422285f8a4b71bf42fc52598f4e0d0292bc5e90bc549560ce821ea40705cc0f3457f8cde480c336857f0c0a002c1c5849ea4a717ec336467386c60e1c005466f8cde15ec3395251853a493e3038258a49b180c335524b8e3e1fd2924c7191085491e2a9875710ba1faa922c85d0f0148de1899236a487150c212524182b6148402a812a8fc721743f147f18e3a1fc42a9523fa13a121c858523d870e006291dc86510c51cee429873aa47342cc26890aaa46f0bac150922f868248bc130523590ba1e3a919c1e5002e0ee2918c341245f1e3c42e87a6a45b0c9c194920f802e483a3edc1050fb61d3e41c874ea457005c1db52298abe0eea913c21903e548960b9820a99e716e43494cf199e633c41b05223864e07ca910cdd31bae0d8290fc15d240e15a41b04791908a1e4290ec6030b01486e2fe8580a433163c2c05217860e08f41b0414782b2051a90ac51f0da5484e00b800aa42309f40e88188a41f16540da513b8e8644ec2b9520d84ee0962905c4c3240d482613b80c8898f057426380eaa40f0574075520582b20cac0a352038afa164c2c88019001546f68de8770a4031f443ed51ff8fce21628fed1370f9d47ee41c872ea3f308348f951f786ca0f5a8fac3d900b11e76432879ca3e70b8c0f9439586c60e528f8c85d104547be3ed91ed907221528f5c20700ad0a161428287068147a62c38580a3cf181c2c0480b909e202a8f2c7011016173a8f1c281031547868c98194a3bf1fe42b9473f903a1cfa8eec6fd0df21bdc63785d918cd2bb626991c495d715b41af835d009a02c2573c6fd0df62bb4573859b15d5472e8e5837ca3b71f9c3e347078e0e000a38ac77508aa1c543f051d9a2f21dba8ebd1730e9d471e37e86fb238d1c46001870f8e221c3a8eac7150ee9474e3ba838123a31c543e451cf825e041403d874d0e5b214c39651cd890e35fa8e5c7c70fce1dca8e4c4891acd2f2e37e86fb0b3e16845e551c78b3e168464351c5890a470e1c091c188aa46fe3e091bd90a61f623e8c8390fa146c637c86f72362182c35551bb805246e61b991b78f661c0437fc6ff000546d6103818aa367052454851b18df21bdc8d8857723191db638a876c8ffb06fc386c6fb0df215cc3fb87fd0e021c343b187dd02de114c12e84650c7546c68d485630ab6463c27a91af86ca46b63058580a35711a48ce51a98df21bdc2bd918ca34f45543eb519ba33611528a6c003229a05c28d2c5dd0bb22eda8c8c1632321468e3f387dea34300fc684519ba33615ca8cfc617233b15cc229919b8ffa466640e87dca32f00440c551958ae61fe438281f30ee208340cc51938ae61dc442987f8a32308440cc518f8df21bdc304918d85c61ab28c5c1bf032d46261ef915ea30f00c48af5185802203428c1c5750dfa1bec2b685690b1a0edc2e251818ad245fe1af835901d603228bec011001545ee3fe8572a2f3213c3b1517787c23422393c84f0e4d45d689c87d0a2e720e438351718c962e428b7c64b22db1924636516b8df61be48b4c2790c71459e8ad83cca2cb0f348b1c7e70fa545861ef83caa2bf456c1e5515d802a002a58ec6fd0df61bdc5928b1d0bb22b4a8adc7090fa145668a287cea2af1f348aac84f0f65454e37d86f7093219aa8a8c6fd0df2172c2e68b8ca29f09ec31c514d8ec6213c37f514b82c615ca8a4c5730702451e3fc914590a61f02384c70922871fec2b94b4f8df61be45a78b770c262de28a0cc630bb2317289fc49f0cd544f62e585cd192944ee38a8800a27320e43fd513790a61dc289ac405070144ce0b18198a2631bec37c86f70cde19ac12585750c7144be2c9866ca25b15b42b483830769) (ReplayFast.packedGroup 6 0x4a7c57f81dd000a1be462886fd189615b42b1835f06a6082c05a8b3913721724684803b0136296c6a5812b043607ac083808ea53f09a437b86f918a21bf4625856d06be0d741a9800d041602d459c89b90b92371c684816700762e6c0608a5aa3e309a437d86f7189e1bf4625929f15fe16746e191f106a60d741058935001a002c95280ed2546379c953c1bd19a94a9613491f10dee24d41a9835d0416003400586fb189e1bf4625929f15fe16742ad835f0696366c09282e100b2043c03e814ca5471bec37b8c4f0dfa312c94f8aff0b3a366c2ad835f0696004c6b981491a8604bc55552a18036335294fc269252f0d741ac81e6a51324d400551f184d21bdc37d8c4f0df2314437e8c4b06ba0d6459c85c91c7216740f38afea3c7451c2b947818af618e20ffc22d0b920bec0ff85ef23e21e02603c58723c509a613486fb0dee313c37e8c4b0b36301c2cc9272a46715b42b4835d06b248ca930c01703c945d62c38281232d2f7e2b6835f06ba02d25e7c6110fef1fdc2b94bcd8d5a0b9c8d842698dee09a413b8b9a977b161437e86fb0b1e074c2de47f78fee2ece38087b306d509a637b86f918a21bec62782ab05ee184c12e82690b0a059449986ed04c61e3c38b88410d0612c460380110ae606242d587f70e021ecc37d82690b0a1bf42dd8bb1873e0dba134c6fb0dee313c37c8c510dfa312c71c85c9167209a42c381811c76184c5cd42698dee1be46288e3904d238ec35b8b959c822cae30586f90dee4632134c6f90df609a48b44ae58fee15ca134c60f0dee1be46288e3902ca1bec62785fd0bfe390414086bd173618ec23282ab1c521bb41b982690f661e3c38087170fae210422884a90d052a462b99175079128fe943816c93db004c05949a597be1a6c62245c58b8a15d42e149138b2a391c1448dea904733241d18cd48c8320a43e5463b8c8215dc31d473386ba06461ac81e4827f1bf437d86f90dee1bb45e88bcd179e06445d884330962166c5de89ed02aa0ac43998b2b045a17242f788250e321d1c074813f00661bdc5de89ed03222ec42b6835f06ba007405a89a4827f1bdc37e8bcd03222ec421986fb179e166c37c8bd10e662cac2e486ed045a17bc413871b0fde1eac41287190e8e208c38b8757253e390c3098b95177a27b41588155152212c406280e5027e28fa399c6f7177a27b454886fd179a1bec5e781911762166c37c8bd1122615b41af835d06b20d4c9448613172a1ccc5d985c71c724a5c10580c7018a49840058059004202cc572801324dd4a5e37e86fb030205cc2e252618dee1bf45e686f917a2171c66c47338dee1bec5e78bbd13da0ac40aa8191176212c437e8bcd08664984948803300aa013451f89a504664a5c39987350e6e1c5c38c871b0eae1d1c3d587ef027e039a948c56d0ac60ff2944c6f7177a27b494f86fd179a1be45e8856d0ac6390c2e38bb324c24a841fe52618dee2ef44f681911762007494489a4977b2a4437b86fd179a1bec5e781911762166c25886f917a21bb41ae835325462ef405f80b9172a28fc17b82ab0d064a44420820b0e2e05949304bbd95221bdc37d8bcf0df22ef45e852a3a53e2a4437b86fd179a1bec5e786f917a22cac2e48e43177b184c5de529f95221bdc37e8bcd0df62f3c0c88bb10b3610cc37c8bd10dda183c94f85830b7615ec31c92a3165608b42e482fb0bde208c38b885b0d96143c0628a3ea5474a7c2c186fb0df21bf40c885bb0af618e42c785c506b249ba950c0330dee1bf45e686fb179e06445d8859b096210cc37682b10d06210c38c929102aa1cd451f8049134a08cc053529180661bdc37e8bcd0df62f3c0c88bb10b3612c437c8bd10dda4a4495485c7134a01345d9529f8c1e2a4437b86fd179a1bec5e781911762166c25886f917a215b42b18e390b92171c5958bb307fa00cc0268055134a28fc95482b1055627b45dec0bf17292a4637c86f717a21bec5e78bbd0c221bf45e681911762166c2b685690ac60d641b48bb307fa00cc548836d1c861724595804d00aa269451f929f25552a462b1856d0dee1be45e886fd179a06445d8836917660ff401986fb179e166c1ae83591c721724595804d00aa269451f92ab055e0aac572920317290db637e86fb0df2160c31b857b0b75064637b86fb179e1bf45e686f917a215b42b481911766171c5488bbd0c22390c1dd858306d92a4637b86fd179a1be45e881911766171c2b6856906be0d741db8a91254202d468489a5007a4a940618a3ea54300342b4856d076e4a94548c6f70dfa2f3437c8bd103222ecc2e3855b06be0d741ac8353069600541c5814d243e35dc5e28a9101aa27b20c8d2a30dee244c2b685690ac60d7c1ae835906a60d2c0c88ae524da0ff4006800b002a02cc90f89a5003627b20c8c56d0ad24a9c95092af1c8615b42b18e390b624ac40c883fca5631bec37c836d8c0218da0c8d2a1036e0f641cf856908ca49b41b687b30f6a1c04382876f0e46064437b8913177700340054191a5460e7c37b8911002a005c1c380231a9637ac5dd806d03214abe37b86fb179e1be45e889130ada15a42b1835f06ba0d643088613177a2e5493680c507fa00340058015002e02cc9378056a5431bdc37d8bcf0dfa2f3437c8bd1122615b42b4856306b217249508b2b251226941fe83bb076e)) (q (ReplayFast.packedGroup 6 0x32844ff8a07056212d43768569254a127c252844b0c8614c430784770cfe11bc63c45318ab61bdc37e89ff140e0d2c1af814d158a4a942b6853124d247da952c6fd0dee15b41af835d071e0e2c63480b3184e270c00e806b197502e637b86fd0ab60d2c1af814d158a27fc503895f01724a8406a8c8b07a61bdc37e895f071e14c41ea52a18dee1bec37e8ca113fe281c15884b502aa00cc37c8ca31af6039430886130e8a31e45d28717018a1d5c2178a688a631bdc37e855b06960d7c0a68ac50df2328c37d8ca10ad2127c22b84ed18f218446d18d4f025e35ea09bc6f70dfa156c1a5835f029a2b1437c8ca30df632842b685690a5214c42968c9718d2322c1c7849f083e115c27683cf18f202e43088da3026e353a94fc95f001502fe37c86f70dfa328c37d8ca10c22184c63c80bf17491e564328794a517054c0798529248f491c09052898ada158c3ab842f00660ff291ec487191548ae3f9874aa3e3380c2028e1896c72d8c5bd8377170d4606009800a885f0bf409144298dfa1bdc217842918d145a638e81550e9603a2555cdef1af60d641a5829d1c9a0a2409f49e38dfa1bdc4f1859b1555278e37e86f713c6309a656c59d25412ce62b6835f06ba020405847378e8e21143f6471b8e361cda3aec8650eb91c1638287c106f926e637e86f90dee2b1c2e38ac4906b214c41a470b8e16000a49ac5870c711b0e03f86c3195a208c2b4856d076e2ce465686fb0df20d741ac893503ce0a042c3863b0c7211dc2fd91689047208c1d589b8a2d3156c2b4849d0dee2ce460d914f9c0e38b42428e46995b15a42b683b70dfa1bec37c85830b8a16ec09e857b22d12ce637e86f90dee30ac2e38c268d871b0c2c18b6e84d31bf437c86f704d22ce46514c4f818e002a61dc35d06a6082c1348afe96df1bec37c914e82d305a4943837095f302d44e146c3817201fc1ae835906a60d2c90f86c2926b15b42b483bb0dfa1bec37b89351c7232846138aab8b422c82504c587031127e68be81e68d8715b42b483bb06c61bec37c855b06ba0d6436181e703ca0a042c385950c7618e41cd84770bf61282361c56d0ad20eec37d86f90dee1e0449a85c7194a30ac5058b270b361b0a49ac56d0ad20eec37d86f71c7233641d589e3185102e603f86f70ada15a41ae8359155630ec5b783bb017224d400b81e50f02171c71c8cd91bd6070c4b7c3ab15f124d655580b916de30ec03f835d06b225bc49a828103cd25be0048b6f155602e44b78c3b00fe1bec37c856d0ad2156c1af835d06b20d2c31d8477126a079c0f281a50342161c009858124d204fc24f814d0bf60f4c6278e4713db0f7c71049358ada15a41dd86f70f0224d42e389ed1c72278e2ce8af892df15b42b483bb12de278a05cc6fb0df202e405b863a93c715b42b483bb0dfa1bec37b8a07141227b44fc496f8df61bdc2b6856906be0d741ac8015002e02cc0f2920712de1e044f18a0913f2167400f8cd496df2aac2c1860116dd313e37e86f7195a2adc64580d3189d32b637e86fb0dee192406b8ca1189f171c6bb4c3b8df21bdc2b685690ab60d7c1ae8359069630ec00a80170166053490389c7158e282c625836d247a0e2c6378c9100d6035468b4c4b8df21bdc37d8ca50dfa328c2b68569077630ac2cd801d19a930ee37c86f70df6329437e8ca30ada15a41db836d13da30aa5cdc6fb0df21bdc652864919212dbe37d86f90c72031431b4b398b962d3257fc6f90dee1bf4651856d06be0d741a980b50416271c5a6803f0b963422555c00504f6460252dc29d04ad09a637e86f704d127fe1ae835906a60d2c90f49ed8b36208c4dcc3a51c0524d637e86fb0ad215b41db85c50dee30a45048b250042208a3c0c6fd0df6171437b8ca1140e2c8461385a10d87008466a42698b8e17345a5407f8dfa1bec37b893504d247c494f92a900fe160c005928b0ada15a41ae835913da01641b6922b03b90db62c186fd0df61be41b685bb018a1e0209ec6fd0df615b42b4835d06b207741db858f0b7501fe36186fd0dee312c37c8c51027a172459c92a900fe01244dc84350466055c092803323e2166437d8c4f0dda156c1af834b195a30ec2568611104e1a0c6d18b9b1086212405b87190e3a27fc39a874b01ca028c0978149155501fe94f82690dee1bf462586f918a224d400592a900661bec62786ed0ada0d7c1ae8a5b00b2054c28782fd02461d5c4f6871715fe1e9c11880b300fe01f45b78aab06420abc1a04cada3e2166437d86f7189e1be462886ed017203144ff8b9b096a209a4f6c56d06be0d741ac89ed03b9209e30982f704ca1a0c3c7c78f10ba2102361c6fb0dee313c2b483590562481c4ff45ef86e64a1c0b7413d827a4a7c37b9288827b17bc009813c8bdf33641348dc70dee0d741ac92a4827b47c42cc86fd0dee312c2b6835d06be02cc4dc82330dda10d42f788270e361fbc3d588250e32210c6a58cad0df6313c37c8c510ab60d641a9834b1aee487c0a689ff155612d4158813d02761a0c2a986c30681453e300914ea5534a7c13486fd0dee312c37c8c5106a60d741058b390b922f7c4dc8935001634246e3835919b2026c6a58013254b07746f581bd15fd4a8e10d81b0a53f09a437b86f918a21bf4625835d06a64a7c006820b1672172466c529f801a0d641ae82690dee) (q (ReplayFast.packedGroup 6 0x328c37d8ca10ada0d7c1ae835906a60d2c05a921f1386281c025807f007a32dc00d8b210d86342c3098ba50112027e1348d0881130d741a99224809715b4024804b0ac60fe2025c6fd0dee027c0508c7906ba0d2c1a98359104e487c0448c9709da257c37d804b0aee15ec05c87810fc616ec4fc40b98dfa1bdc04f80ed014231e402586fb19420d741a5835306b2209c90f8a07056212d40448c9709da1be465182fd0a1e054c37685690ab6047c3ab8717108249cc2cc86830d02184c3218ba50942093409b40a18dee1bec37e8ca106ba0d2c1a98359243e281c15884b50ada0d7c02480b513861be465181530dda15a430888430e2e1d1442080e90d0600742cc83bb184d012e37b86fd06ba0d2c1a98359104e487c503856d06be012405a89c3013e022464b84ed12be15a42ad80bf00161f8c025801b164248cc05c85ab093e028464580d51589012e37b86fd0ada0d741af8049016a270c2b48cb7009600f493692a88fc71bdc37e835d06960d4c1ac921f140e15b41af8049016a270c2b4855b184e1e0400e80b919a2127c91e8cc8817f119437b86fd06ba0d2c1a98359243e281c2b6835f009202d44e1809f0112325c27680bf184e007465b8cd1007a1ece22987a78fae1c0638087b306e5107e2b4855b0942127c2c88398817f1bec37c856d0ad2158c1dd847d018e160c31c408989920222050c55b06960d7c0a686fd0df61bdc2b489ff002a004c503849f0cd6107a044c09f0232012437e86f712be156c1af835d06a60d2c8fb8111029a0234044927f03dd027e02486fd0dee156c1af834b02922b140508c9701e614a467780bf140e1bdc37d86fd19420ac425a86f919460bf4287815300921bb42b6835f06ba047c3ab87170e8a1fac0748553013e2be205fc6f70dfa0d2c2ad835f02922b1407980490ada158c05f40a18dee1bf4024856d0ac602843d38a07017f02fc3f18da28f4f1bdc37e86fb1942028437c8ca30f4e31e43088da310b709ec31d40a18dee1bf44af80a110b6002a3d3c6f70dfa0d2c2ad882706be052456286f919461bec65086ed0ad2158c25a82b101aa322c22b84a109ee190c34a87a70c1e11f23d3c2fd0a1e1b1c947867e81431bdc37e834b0ab6209c1af8149158a04cc0988b3918f21bdc37d86fd194212b437c8ca305fa143c0a980490dda15b41af835d06b20d4c1a580b5243e210c4e18a070e2e0ac43a287a70fd603a41a080a10aa52ce637b86fd0696156c1af8149158a01242b685690ac602f450380d51916115c3f1847c90b71bdc37e834b0ab6209c1af8149158a04bc024895f06ba0d641a99253236601fc1e98b39138600f46748013243e32dc0ee885b140d494e2b48359240e001408c9208a36701249484d5b8112499a634c26900fd216e00d8b2090871bdc37e856d06ba0d7c02480b51086270a413c6f70dfa15b41ae835f009202d44e188270e2e210e3ab86f919460bf42878563108600f41fe92a89087054c09148278dee1bf40a986fb19421d144ff8a07096a0ac407247e387fa1b0a3bdc6fb0dee164c14c874b8c0e19b238ec8290ef51c660068207030d19ce37d86f724a515362ff8636886321143a3436d8f520d02024c00d00921bdc37e929e867f37bc6e581bd19b904ee1ae834b24a902e600286fd0dee1bec2ad835f06ba0d641a58015002e05340f281dd158a16342c292a50b76322c33980d518d201ac68b404b800a1bf437b855b06be0d2c339801518d232ec0a6806b1589012637b86fb0dfa32844ff8a07056212d401986f919460d641a9804b067e0bf417b82fb14d22e945a581252482012403f89c3086214c400e801b184e2c84919926f02e616c400b813c80971bdc37d86fd194227fc50382b1096a00cc37c8ca30dda0d7c05c854d0a1e141c2858a6918f201fc09280c500aa012c5d28b4b1386184c115836d24ce2b1409d86830b3214c400e801b184e48cc590453182aa46ca214c747108a1cd209dc1551086212438c871d0e6a1ea43a580a3068204ec072436d8df21bdc37e8ca30df632840628ba50c26281c2b48015002649b42148c2706da007466e40b98dee1bec37e8ca113fe281c15884b50dda02e400a80130852166429886810d06190c307841f254114c637b86fb0dfa32844ff8a07056212d40aa80330df2328c37685690ab60d7c1a5884110921c5c38e87570e9610bc0728a69024a052456280d51916127c22587e3104e11be63c80c5174910a62b6856906ba0d640f283b90f01107e37e86f70ad2156c1ac834b094a0a7409bcc8b01ae04fa05cc6f70df61bf465089ff140e12d40aa80330dda15b42b485630ab60d7c1a5814d158a04dc05c846f01aa322c952841f093e31a4298885b08ae325c1f9807f077e10a470e8d3724d609a40358a690092270a42dc00513fe1be437b86fd19461bec6508c79019618440928da3025e353a298c56d0ac60fcc361446f8dee1bec37e8ca113fe281c15884b502aa00cc37c8ca30dda158c2ad8d6b01ca4a843a2860f0e2e1d5c42d842f0d8e29a434a812509f2356c26a8c9681731bdc37e855b06960d7c0a68ac50df632844ff8a07056212d40aa86f919461bb405c846f1916035468b80e50e8a1d1c38b871925121ea4534812500aa012c6ad8b4b138604d4115834088df1bdc37e855b06960d7c0a68ac50df6) (ReplayFast.packedGroup 6 0x2c3a613cc830d323212603c8010ae52f9e060810e97cb327c58f85a118492f462b6856907692e9e34e869b01752e962bd835906962e6e14e825a97271a646304b89880a381a5aac6f90dee2f8c5f3869717c92d3637c807f17ba1a5c5ec49958bae26540358a82969717742ed80489673058c8f04aad8dee0d741a58d1b1aae101426a8d2f0b2a164410f8d530dae01242ed8b8894ff1bf437b8aaf155a176453f4b318b36317a593cc431882172459a4b218ae6451c1be4ac580fe1bf437c8c2f0bae2cc42e48c3294d32d7460885d9181928fe097872f80f6000c8b9872e94170d7c6ad4a0782a60ab407446218c4218bc2c049ff847e02c24fcc5390dd5270e5aa91711709259e22482470165210e18886d0904b10fc28985708c6718cc28d86ce8fc71be415f86270d1d1f2e30384628d930bf436440bf86aa0d1405f474789560354072450d8022497a091c157007a143409147378006475c08047358bfe0d9c23b84608e2f0ac425a85530e6e039205dc6f70df215b41ae835f0f9602d44e381570df632942b4835901d6282c15884b50e2e21143a380bb1856007407440bb8dee1be41af83590ad203ac5058717108a1d1c2b6835d0f9602d44e386fb194a12d4158815701762c9c00d80e881771bdc37c856d0f9615a41db80bb002a259c8be80150ada0d741af80b50ab60d641a9834b03ba086c047814905c2082c0f547178dee1be42b6835d06be1f2c05a89c71896166402484350466055c05d80610dda15a42b18735104a0294949801d003630ac59383fd076e314438b8015187605d44e147cb8df21bdc4b3800d0016003405d86f90dee1bf437d856d0ad20d741ac801500260edc61588230b8a07742c2820704ee062a38fc6030d591c5e37b86f918a22d3401f809e8c4747440cb4433843607ca05dc6f90dee0d7c2b6835d017602cc4e340bd8b22281a05dc0bb13fe11944fc84331a461be437b8965001a02f40618cbb19d2282c535801d003600ec51f83708177188c2198d4f13f21c7c38b86f90dee1bec652896706be156c1ae8359069631f430a8ba70c1a117c0a68d17158e27fc05d8cbb1416007400d80d318562c9c5e8838303ba066c3f1471f8866188c6a786f90dee15a42b18a691a7d15fe23e80ce88670d7c2b4835901d61bdc37c856d06ba0d7c05989c713f215a42ad83590696282c2198ac500362c9c0ee877b029a1284563871f00d22f440cd8b9288671be437b8a0b0dee1be42b6835d06be1c5c219857f0166271c2ad835906960534563806900d62e4c63783831922210c06a871f197e2f4400d829d03362c9a3a2c00d019d15fe37c86f706be15a41ac8b2113f21be437b86fb194a01241af856d06ba0d6405981e70e8910ce59c80490df21bdc37d8ca51856166c66a86fb0e2e16342bf86f90dee259c1cd8049185610cc65284b106ea166c1d787cb10521d24311835f0ad2156c1ac834b029a2b1c0a88ac5093233740758ce1141619f40744b398df21bdc615835f0ada15a41ae83590166271c00e8b2181d6282a57fcd4f1a8619e46a94af98c1a1602421c60510852b163118cdd0df21bdc2b4856319a229a623e846918f9293e15781cc93f31be437b801113f1281e30291528e2f281c37b86f90ada15a41db8a4f1856208c5de8716949f15b437c86f70ac60ff457f8c50940f15fc37c86f712ce2eea38bc56d0ab60d741a5871693871be437b89c293ff1be437b89f98afe270e4b3800a8e2f109410f87e28aff1be437b857f18560d7c2b685690ab60d741ac834b0166271c38b801701d605345058ac7003a32ec034821f17251c5e38b856d06ba15fc37e86fb0ab60d2c2e2842524aa1f8e37c86f718de01242ed8b928e2f1bdc37c87170aff270c37c86f70afe31ba39cc7f30e7115fe00286f90dee012437d85690ab60d741a585db1726087c4ff81a7002e282c5e8857f0fc5270e2b6855b070e10924afc233086a028a421c6fb0dee162c33547e3894a1c7a3c0cd73090e38a23a2c9c7195a2c9a311c6f90dee259c3c086230df21bdc1af856d06ba0d640028c071086005c00a81dd0166271c3f185830e89210e37c86f70ada15a45b78583076a1c5e4118c2a8c47188c38b46c38bf6160c2c585808c471b0c02486f70df201344e384350466015400680330df632944b389ff1416032406582b1096a18d43118531003600746258b27185616ae2d58580908315b42ad8422904f15b42b183f28fc71be437b86fb194a01241af856906ba0d6400b81df01d62c9c6568a0a8f032eec38b442f8a1e10bc3c086ca813f027c03f471f8df21bdc5cd871f19211e0642f875b8fe61d6a3b0c5fb0b011d5e2c683ba8e8b1bf437d858d0b791c7e06b8d7e8e2f4a44361446f8b2a16346f382698bd237aa025c04b14ca293c07f8a248097012c54d80f317f104de2f48d9a817f165410f40b986c6105c1eb40a18e3e1d82025c0f901e22afa024c0490ac6012c2b683fc81131bec37c80c1018618ea025c6f70dfa15b41ae835f009202d44e1804b0ad20d643618cdd01122c8400d9207140d012e37b86fd009629a437c8ca30df63284308861308dd022637b86fd0ada0d741af8049016a270c05086f919461bec6508089174a184c02486c31a1601fc1f68e42814301fc02486fd0dee2d2c13491a08097012437c86f70dfa)))) (q (q (ReplayFast.packedGroup 6 0x27c2c58733155637dc71b8b5f090e360a5afc58b1c822f442b4855b093e2c464f186fb0dee19bc58682830bb2175c5824aab8ad2156c24f8aaa961717a462e4acf959e2b545684ae7808a082a555c58b17a215f439986fb0dee19bc1418aab23ee0f541ff8b0b03e62c4c1068c5f0f022cf45738bd5174e166c65b4b0b8dee1bec33782830b1615ec12591311616317c0b187811906058c1a5855b06be05241a981ef16c2490437d86f716222e042ec80bb13c6326c5af8ba297031bf437d86f9192a2c545cf8c9316bf184c71d4b119622278c6cd84d31c512c4637e86f90bb21a5c5f28ac314ce03cc6cd4b0b8dee1bec33782830b162b341068b051bce37ac2f48b0c960b474c8994acd8dfa1bdc5668d9b1c52134c5c08c850bb231fa555c55b0ada10745858c5f02c62c441068aab22661dd43d188210ee61f9c3e986fb167a451c2f1859b0b3e2c12588c56d0ab610744118a6923e22d2c5af4a698dfa1bdc5344b0b8ada156c20e8b5516de47c458889e3238e1a5c5854b6f8df21bdc62c8c5b0d2e314a5aac6f90dee306c609869718312cf68e5913296271be437b8c27174e2fc434b8bee9557101470b84871ad5297637c85e516aa2e9c5c94a0b90722062500c4d118a527ae36b84d30912321204fc09f01d70b845d2409f8ad2156c555849d0dee158c27b809f1c26383c6ff8d8f0dae134c8e48c84813f156c2b18aab09ee03ac2cb857d0ada027c8fb83d5011646841fe409f955603ac5fd855b0ac613dc2cb8569093a15d42b6841d14022e940f4809f23422dbc4f5409f8dee0d7c2b6856306a604ac1fc8c690dae101459e8a5d013e010403f4a019c4238cc20284cf182a314a075caab03e60b1c17080eb1c26383c6ed8dff1b1e1b5c0b184d319dd03ae55581f305c2165c2ad856309ee07bc2b4849d17f645cc0758a010dae15ec37b835906960a7460a8257138604fc937818f1625280637b8cdc81d747dc1af856906b20d2c6d38e3309a632b4505829d182a35fc0758ab3177e034c5004cad9be6058c8d08caca2e715a42ad849d0ada0d641a5841d1ab60a7460a89c316962d4a6adc6fd0dee38847198405099e356a5fdc55b0ac613dc6fb8e531c6e058c2428bfb22e647da5fdcbfb24ee389265bc59f162d2fee7298e371b56389426891c4955715f42bd85630ab632dc22f846323062e9417084f90dfa165c2be857b0df615a41ae835906962fec045829d07a6095c93685c504ee07724f5c20d0dae02ec55586b71bd6058c4f54bfb8afa15ec1ac834b053a2fea8ebd1370f69460e2bd81ef0b2e0d641a5829d04ae49bc8c151d18dae1a928e6c5c700fd31a67108e1d0dae31a28d9c17f041546862be800b06ba0d6400781dd2305215693b8854a2e70ffc8a45171873e454e0db85c4a28f366c70c8d238062343e26a83cc90ab00c45d747718ada156c1ae834b1aae34ac6978d0f0b16087c2128d4303e60b8468d91470992348c163858b1a86058c37e86fb0dee19bc14185730ff21fec42988390f821dc442a8199032e1a945a585d906fa168463251478afa1bf437b83d71a6e101426a8d5ba2822dca691c47f03e60b1c0b186fd0df613242b987f90ff6214c41c87c10ee221541c0837f0d4a2d2c2eb8b8b0b420652687cd2f1aae1bdc2b6855b06ba0d2c6a98cb71a1e34fc242821f084a1b5c5a98b4b170d309e37c86f7184e2faa687cd57196e354c69581630afa15ec1ae834b08c6132410f81f30dae0b1c677c6a50e131c2442a4bdf801a2f7a674c16322912c5637e86fb183a324c2d08b1495a31bf437d8ad097af09a45ea470f80061c3c3b94ae78df61ccc5e88ae717aa167c2ce8bd699bb378c6c586d7090a134c6424cd582c649c265bc55b0ad21292656cd0f005231be2b980030e1e1ffa614cc1518de383a60acc29182932860b1919a992331b45bb8c8b8bb231925a9c6fd0dee2d4c5b84c83841a49c263ecbb518f3191c62b4c6fa39237fa566c9e3159a17645864c29890a12346b74b0d8dfa2c325fdcc4f04ad2f564f186fd0df62f9434c8ae717f616845ea4be58dfa1bec37c8be4963f1bf437c818f0bb22c7c34b8b14964b30a44f186970dae2c945884c15a39a38ca586cb0d238e3052630c55b0ad212946ab8d431aa634bc68b86d7091a312a614cc6113c61b5c592ce331afe121c70749e38df61bdc02489e3164a167c6144c618dfa312c36b8e0f1c6611543ec88530f820e041bf85d7238e2c325b1c6a523de11525afcacd0dfa1bdc62f8b6107fe0ddc5b185d716bd317e6b184871bc52d860cc87730eea1f9c3d187c710420df42f1859b0b3e2c72566c6fd0df62b3256ac59d0b3e2d82567c6f90dee2b5c56a8697159d2b465c58ad10b422d7a628c57d0af613b42314c4b8df61bdc0248c8f0b3a2c4a5c2c5e91c952b365c28acd0b3a2e0a5e5c57b04b52ebe1c08ae380061f04429870295c31bf437d8ae117962eb42ce8bae95c31bf437d8ae115c6166c56c4bc3a326065a581cbc115ba16745e14aef96062c142cd8aee964b1bec37b89e3164930ee36b85e493871bec37b89c296bb1bf437d8b7716ea166c5ae4b118df22c448e38c189857156c2b484a50dfa1bdc7298e1324ee360c2468b5398b6176462a49c3938630ac323864516a530ae37b86fb138604fc3248b86902f214c40b4b0f8b36) (q (ReplayFast.packedGroup 6 0x2b54569859b1591218e4318e0f013e01842b685630ab60d741a591a91ca6109410f81f305c213dc8fb8d5a94d30b8412d4a5d8df21bdc2b1855b18b631645b7869909ee0b845f0470d9bb612146f1446f8df61c3423748638ad2156c24e809f00c20d741a591a9043e07cc170886293d71b5c35b80ba922710242068dfa90c7156c2b184f700c20d2c1ae821f06b20a741d382111385215635b8e0a9047376c1448d668ffb26840348a8a8f03121471b47639bee0a246c1470d8df62c348e38b0e8727380c7208d9b15da38a204fc57b0df21bdc8c6809f0b26163c3868d571a86354c36b839300911c3604f857d0bdf0d7c2ad835d06a60d2c10d801303de07cc00582e10292023c0088ae688df2c3460b859d15e1102e0b883798ae64a043b1420f82c217ba075c1f30352096a04fc57b0df21bdc8c6809f0afa158c2ad837901d613e4205820f1aae105c1e9857d002a002c1af856d0ac6156c1a581490122011c1fe440b86f2158c2ad809f01d613e42c88d53082e15f400a800b06be156c1a5814917be0242107c09f0dae083a201cd43072717a46a5420f8b220d641a5829d0092163409f846f0512083c2f48d7281d716440754379813e16442c6857d0af60d641a580eb06f2118c1c4839300160a7412b840b0e1a37dc7208e530806360a386c09f0afa15ec23183890b220d641a5829d071a0f5c2c684d71c7a369c7108d7f15c2135458a85e91225135e36b813f13c6379c1448d7288170d741ac817903bd100e1448ae086f3027c2c880eb0b1a1bec37b837923ee0e1420b8d571a86354c69f8d1b0dae134c0248c9b0b3630821bcc09f0b2203ac2c6857d0af61bec1ae835906a60d2c1bc8d571bee39047298dab1c6e389400a873302c61344005877109ae1e04201824b03e205fc91081bf162e1c3420544038af615d437d86f90c72393c33c8ba1233e32621bcc09f0b2203ac2c686fb0df21f2c2018e3d1be638cc39981630ee21ff472687df058e1a641bc8b190b3a32623fec1630af645ac3fe8dce8fbf1fec72344038dae027c2c687cb0fbe1ccc20187711c511f7e37b856d0ab6108c69b8aad18c5100e36b858d0afa1bdc00a873300161dc458d8de708061f7c12581f102fe4a9c6e147df8dee255405d857b0aea1bec37c86391746467c71d44038dae15ec12d813f058e100c5b147cb8f964a546cb47cb89a6133c6c947818dfa1bec5e48bc70b3a2b7a3b8c6fb0dee012464d859d1635135e37e86fb0c96191c6408c93162e0e242cf8c1e881719e472744038df61bdc36b864919350e9e2ad856909421bdc6fb8d8b1be6358c4f58de286f31bf437c8049192a1a645f9420f8b22244c6bb409f8af61be437b918d013d063e23f919a813f1dc404f858b031e0b8410783a71c25083e3b8809f031e0b845e58669050607cc106858b17a21ccc1078df71c82360c58884871c6e3144712927707462cf2107c771013e063c1708bcb0cd20a0c0f9820d0b16083c6f3816303321dcc3ba87e70f461f4c3ef882106f23144714878116260f9e264845486f307cc106856d0ab610748f88e1914ba13241e283df1c71083e1708bcb0cd229a20c7c771013e162c2bd85750df61be4555873317a2063c7098ddb1c06058c0e0820f09920e9c163837908ae18dc14243a797a21ccc7018b5f17a90de6264857b058e44c4142ce0b0ff6381a107c58b1c062f442be857b0f9611848fb866904ae2c7c107808b189d083e37d8ace8383278c6c78e130df615b42b1855b09f210746fd84d5162a175c5988c0a831f1dc404f858b15562f44399844b0c8615ec2ba86fd0df61be43768379196637dc72089e3041e11fc3348ae11b060c7c1f383bd170a2f9426b8b1508ae18dc7258e4f0d821afc0c7820d1046100c20586e110c621943f487a50aa60a141d381c115e9208e1c085e30fcb282c3e1418f97ca1bf4568818f163a184458444d78a06149c26b86e10fca1fcc43343e79bee058c6d588551c49083e0b1858b1c822f442be86fb0dee158c2ad866f0f960a0c27c8e4b0bd2083c0f881f303ea08340cc87750f46204c41085d30bc60f641ff83d2841f162c7208e4b0bd22f9458886f70df619bc6c1848313c614ac14181630c8615ec8988e4f0d7e320c7208e4b0bd2278c65986fd0dda2b445a5820f10461b841e7886310ca1fa41d1855307ce30021bcc7711556027c2c5857b0aea1bec37c837909922d8423f866908ae2f2c31b82c7170238e46f38e3b02c61fea5c0c6fb0aea15ec37c863717a21ccc5c08163173f15cc3fc88530f822e4e1d1837e96c3162c37d86f70cde0a0c5348de702c6320c264858b0af607cc16391311c7638e43fdc6b70ae61a8c8f687fa94d3162c5e8873314d22d842bd9131170337bc6f585e90d6e2f925b0cbd10e662f5a534c58b17a21ccc37b86fb0cde0a0c0b18c8302c6278c37b86fb0cde0a0c5348ad10bae2d82534cb4b1701208e4118a689703058c382c5730ff20e8c3824379813e162c555857d0af61f2c230847f08ca2e048fb83d507fe0f64411837917661efa58fc9e3163e2b825c0caab013e15f43e5847f0b162f443998b8119d247c44f185d7162a1a5c5f24b819bce362c6ef8deb09aa17a458a4aab813e162c2b1855b09ee2aac7098e031bfe363c269873317a22c545afc5e91c0d2aae2ad856309ee) (ReplayFast.packedGroup 6 0x15e42b186950ab613e42b484a508c6156c2b484a50ac61a5427c856d083a1bf437b87cb18522dbc64285d718fd2b268d8871f85ce1be437b871e8117022c04f86fb0dee15a42ad86070cd6127c557c3670b012a2e35b8e3a8117022c1b3809f15f126ee1ac834b14fd1cce7078e031c262d7c0bcc6d70091022e59585690ab612740c6835906961ccc14e8c2902f2156c0c687330ad212745e884d7164a38f2027c35d06a6022c046800b021e013c8d940c186b20d2c08b8115010e002c14e80c104a5268604d80788323027c37d86f70ad2156c0c8497b8ad2156c2bb8aa28ec7053408b473186b20d2c2bb8b9a8333031408a416b9b6e06fc0cc91d902d5170e3f387308afb027c37e86fb0ada15a41ae835903ba0e461db85c2870b12341c041a586ba0d640bd81de8323181c89f41799ca639043b18ade81d72a2c03589a0813f0e142be857b06ba0d6404f858f034a068c005825702f2079a04fc38506ba0d6404f858d03c9027e04f806106960d7410f81ef0afa156c2b684250322244c1e98aeb01d607cc1708390832303ac04f806106960d7410f855b0ada10941c281b711de25ec0c8858b23c237ca0c8c35d03220e124bdc0eb013e01841a5835d043e25ea075cb4b013e0d741c2835901d626ec2c581e4937708446f940eb86960d64321829d01d51ff65578069137503ae04f806106960d7410f81ef0afa156c2b684252352158c0f982e10c8603ac27c83d315d60d7c9338569094a2a3c37d86f70ffa31e462d40eb81d615f42bd85690ab62a8e2528462951f1bec37b8a8522da04fa542c6450c962ee24bdc55b0ada027c030842506b20d2c321829d16050e161c285950ab615b404f8061084a164c2c78a8f12f638f4707840d071925ee8d483850b2a156c2b6809f00c210942c7897b1c062b4c72086d7150a08340d485e5027e207c8ed8aa2950b027c2ca858f15a6156c2b68061084a1bdc1af81f305c2499c6cd8a85155d25ee1c28a8f0b2a156c2c9856913c625ec0d48ae10c961294237497b86be027c030857d01d60e142ca855b0ada10941c68913160e499c1e986fd03de2aac575806d00ea26244bf859f12f52a3e2ca858f17a10e1604f806106ba0d2c10f838493472a3c03589a295471bec37b916f070129fe1708b9a936319e43284771954601ac4d8438d8dfa2b9c1c685a10b3a30321c6c6fd0df631942cf8c0e8713278c2b4855b06b20d2c252829d159211ba1c2c0eb013e01842be86fd0df61bdc1af81ef071229fc2c685911be638f41088aab070a1dc42048e2107a62c1c5759267132a0e3253fc389013e01842b6855b15da29fc6f9858b084a2b3c3b88de694ff027c0b18aed071207cc37e86fb05c229fc2c585c51c1e0e7c2068b2094ff156c2b6809f00c210941af926717a22aac5698d9b14fe2a160978d7287230d7c04f806124ce1bf437b840d132a363c6b3812f15090e26075839115de2c248c783889613190c1ac834b05390e262c689c307122aac26b8e40960f13b41eb4b0396a21bec37b8b7b0c8e2dda577c3910c860d641a5829d0c8615a42ad84a513850e461c8858d15db156c2b6809f00c210940f9835f05c2499c5768acf15dd2b5e2b68563155b081c1fe43918c8607cc04f806106be2b5c5768b4b155a0e44173926715df362c53f812f1ac52ab61c28aac95db084404f4ad78c86165a565c6f90dee13ac355483b903a20ea0b8c16102e1215e40e88569593192c57047718dfa1bec5658b770b3a2dd21c6c0491722167456b40eb81d616541ae858d06b207941c643918df61bdc5a582111bce37cc6fb86d7009231b42ce8b06871b0e3404f806101d616541a5835d043e07cc2c8858d0ac6156c8d482e109ee47dc1c882111592102470c8e251c421b5c3e587708723379c6f98de31bbe37dc26786d70ee10e3604f806101d616541a5835d043e07bc2c6857d06b20e141c8838d03be05d4005438d813e0184075859506960d7410f838d08fe16442c68aad02c608445558e3d13860a0c9384aad9bce37cc4f186d723e637da1c6c0eb0b2215a42ad84a1071a027c03080eb0b2a0d2c1ae821f0dfa1bdc5a58aac871b03ac1c6835d0b2a16340c8438d813e0184075859506960d7410f85910ad2156c1c684a116a50e3604f80610b2a0d2c1ae821f0b22163437b8385071a11bc6f38e3d04222e1c36b91a91c81265e4cb806b15092b4e2068e0295a31bf437d86f90dee2f8462a8c5b18ae3164580859d0d323902431cc7d18b503ae431857b01d646a42b4855b10c6164c24e856d013e0184212858f0dfa158c17084f723ee244c5768aef03d22b4c5688781229e1f2c5854ad394ba2b4c7254aef8ad2156c24e86f90dee2d4c5bd8b7916e61a5c3c04aed8ab6158c27b8569093a1bf437b820d16a61e043e5914095571bec5554ae78dfa1bec5774adf8dfa1bec5814ad589e21aaa3c0ce130f02394a386c70d1be52b4e37e86f918aa31642e48b3a95a3380c71e84851c512b3e2068dda955b2e0c2eb8b8690c7156c2b4849f013e218c2ad856d00c210942b191a906960d7410f81f305c213dc8fb89130af61bec37b866f22622ab41258acf16e62d3c3e58e4e959f2b3c1088dda959f084462f4ac98ab6158c27b86fd0df62dd45bb8b7315961f2c2ce8e40955b156c2b68061084a244c5a94aab95a2))) (q (ReplayFast.packedGroup 6 0x17fc2c0457d90ca1e121ebc6d71c490e9e02783670116027c30685810b0a15f2027cb2b009d04f68a28764809f06440278e130dee0d7c2b685690ab60d2c707849d0dae02ec02483a7027a0d942f784251a5e0f4c70385c9185205345a18c5b156e2bac03589bc874f013c7098e0f0dae383c1ac834b053a208c09f413d809e384c70786d70ad2156c24e8dff0dee158c6fd84f3099e30a464240c1827a16f2027c191009d015600683fc809f022c0608bbd0ab615b4027842506be158c1ae835306960e9c1b283d307ae13dc17081f1041601540a6810e874f156c1af8563069613cc31a886305c21d8a060c04f06960d7410f855b0ada10942b180c106ca0f5c0d281f28183013c1a5835d043e156c2b684250ad2127431a878112262d4a027c35f0ada0d740608365009e086c009843303de24e400587f9011d013e06083650ab6022c04f86fd0df6158c1ac834b009e0f5c27b82e103e21cc414e85bd24de094a027c0c107fe0e9c1b2835906960b840f981f1053a013c12943a78ab6158c27b8c2919d20e9a060c56d0ab6107406084330eea24e61af855b06962802060c5630ab613cc2b6841d0ad2127431a87811c4a218c93b82e116a624e40604733858e09a60fa81f0811709a40458ddb16561dec3994a0185c20522134cb2b04d11dd610d8013012d09a6134808b0ef6379c6fb897b0ee926ee17081f28eeb1dd413486fb0dee027c302866b0116379c23f8b9e92f71bf437c81611b6645ac6f78deb0d6e17a44ac44d7890e135a400c4cf23851dd60c8826990020d94134808b013e15b42b4855b1656394c7208df70eea18342c0897b084a355c2068bd1094a26ea3bac08b04d22cac6fb88010ada156c3ba84251aae1034500477596560d9404f821b03e61dd44bd858093770a1437e86fb071a26ec0cd8b5316ba19146454a018ad2156c24e86fd0df6394c7208781050a315c5a98c550b3a066c58048638ada156c20e8e2524ee2802400c08b04d220042b6855b083a15a45958e531c4a218c93b860d0fbe096c2528d83185612345b8819b15a1218e1348b2b1ca6022c400856d0ab610742b4849d10c6244c3c08b5314020a140cd82e115a128062ad856309ea15a424e8e251c6e1e045008daa90c715a42ad849d0ada107410d91f31c4a1e0493b8b5290032cac6fb440380624592142ca8f0df61bdc4314269900209a41428367013e15b42b4855b0c1a16044bd8425160e12945e886f7080629fc2068d5314ba1b5c1d18c1a880738f46b986d7091a100a53fc55b06960d7c0a589bb0dae354c6d38d7f025e0e8c54e49bb8df61bdc0248c6d0b3630424bdc09f0436004c4bd81b084d3022c6f38df30dae09a402447d3a3fe1f4a400c08b050a15b42ad841d13760d9c34a835f0ad2158c1a5860d0fbe0964252846308be13e4400814d018a043a52ecd53091a345a489c913080a34da4ddc6fb0dee15b42b48de71be6377c36b8405009231b42cd83b5182125ee1ae8359043607bc0bb81e690030d7c2b6835d0436004c04981eb00161fe602280b48fbf18341b385690ac6156c17084f91545100e37b804918b6103420144d7881a470a142cc29013e135c31a8365050a16042b4855b093a1a542b687df03e6086c12d8425033629742068c608fbf0d9434a856d0ac6156c1ae835305c213dc8fb83d5084a2f4410d8013159a07bc0bb87c784161f06029800a850b135c31a85690ab6127434a856d0c021dd40f9821b084a30a434a828515fe103452e4775813e15b42b1855b05c2094427b91f7084a1c3610d8013036918d62b4855b093a15b420e8c290ac6156c34a84f30dee2dbc589840505c238843e586d71909135e2b4855b093a022c1ae83591bce37cc38686d7050a312c33c81df22d637ba1c9c3650b010a1634a86fb0df21bdc2b1855b191a323c34c869717da32040d2c2e109ed05ae10d80130b0209440da408b8df21bdc045857702d606945e68e12834b069404f816301161bec2bb86f70cda0a0c335847f05090e2617381f2834b0634045816b1656394c0d28e4117a20e220d2c57706b20d2c0d28a5a82d71bec0458577013e1bdc0b587c70cda0a0c70183930eea1e8c400914a88df087c0f7439382c6065c0e18cc882d71bec0458577013e1bdc0b5866d0cd611fc1418163050b0a144dd8380850b058c8f1416b8116058c0b582c724f607cc2b98283041a1fe489b913283831b5c677416b82d60704264808b0af215dc0c681630ad2156c1ac834b094a0a7422f825717a2069431a828509ae38f2142c3890fbe39320e0c08b0af225ea0b5c08b0aee06341ac834b14fe15a42ad849d02d61a54045856309ee47dc1ff8bd1050a30a41c08b550f9247540e04285872638f20e0c18d02c60d741ac91c708de06540ef820d02ee07ba0b5c6fb011615dc04f86f70f821f1c33682831c06058c0e0924f04ba07c40f981f5030208340b541c18f8237ec7018695031a058c1ae8359058e0b846c784d517a207040ef916b05091f1e34a87328f83022c2bb86fb0dee027c3e3866d0506058c3e082e123291f0604585770df61bdc04f87c70cd6156c336847f050615b420e816317a21f044ddcb4b24e11f1e0458577031a26ec56747c18aee06340b183810f821f1c42987e70f9e1dcc8a3838d036e06940cb8ad38506095a567c08b0aee) (q (ReplayFast.packedGroup 6 0x87a66ecda7018235fa432c47f10c933263bd8de2996f11a44224cad8ad2158c22b847c993708440ca4c99805a1c42649d1a30f7611a42278b8506e1113e234844e992318445bdd28306e105fe0bf8258932f265c6958d530512345a4cbc6f71922265c5bd4c918dee2d2c3fe47ada51a1eb25c5cb8b0dfa1bec37b8c908e2b1c548994c8ba3aa44ca642c4cf08a92e362eb8b8c98d320ec8bd46618cc231a2641c1632285320671484691c75281e0138a0692bf009c4af4c7f9c661b5c71b4c7d9c821b5c71e4c79802e0772636c3ff078931a62b4855b0c1a1282632c765226e065a631d1df0fea16a25c8d16906812e2e5a586fd0df61bdc5c585d717212aae5558b4b071931861d1836f18bf4a641be4c5b85721a4262cc08d0299315e28884f898ab182c9064c53847617da628c0170369312e25f84b7072930ae2f48b3b0ba530a630484ef08c1309e1cf85be984308e405a4c1fa34611524dec20d1379306e6b98d7106c13066363928d24b1305e1ef83730796305623284c908c1304e1448196981f11fc606c46508bd302e2778b2497f70a0c8994bf186ce002a5f7c307046a0d825f6c6b30d5a14545ae4be19a0634041b04bdf9b2e36541b04bd788d2187a5ead15516e52f4612085f69747163c5d14bcb874a39b25e4c283032d2f1e36085030ec52efe1d28e9c961312245844bb3890a0dfa5d2c43b07312e8e0e981b097430eac51f4b9b8fa20f2a5c3c451170b0e7c23f839a9707005c00a8f76970316341cc4b77802e00547c64b7588fe44d25b9c3df06e52dc63838b1f0fa2214a5b7c60908c2117c24784e296c31ac4356833310a92d7e35986ab060a1b4a5aec30b0da52d5615c868e96a70dbc943816c96a308348994b4f8386065a5a1c47508c1214e1cf885289c7136c2718570967b1ac436983430dd52cee4058ae4966345e45774b258c12118a58fd1b706dd2c768ed838094ff005c53f4b1b888217da58cc43b0bed2c5e23288449623097431d4b0fa3b60dfa586c5e90b4d2c2e2fe85830b012c2614480de95ff455c1b74aef837a05b2576d1e322692bae202837a95cf0a24899475f8ebe0d02568c3df15212b3e9418a3e959b0ea41bf4aa387563a5a422c8450ae52a768df8450951f110c059427f84fe062a53fc36317752976198814c947f0f7c1b74a078136010a500c3a506fd27fe13d884e93f312142448fdc90a7214c1cc49c3838a05b24dec2830369265623f83ff0739259e0db81b092bf026c3838729008524e63db87ff0ba9244e41a865090cb11a422848638d6a179c2e7485d824a017a429c3ff0791213e30582e504b121168d18450907348041e547a78f4e1142417c5fd23d120ae26884549053101c1c0440b82c2102a40ec5dd13291c5e0aa8716885f054c217480f8a0a4a2a402c2b524a107fe37881fe8fe712bc503474782aa1d1a364c6f10d911f9e15d92168f471bec67946838de61a0a340c6f30d0104860a98120823f054c08f46e18dde1b8233fc6f30cfd1b1637886c482db05840b6416f82c205ba053c157014d028e0ab80a281d3055407440e582aa0392073c15501cd1b1e37886c68d971bc4365475f8fe61d7a001c7a300051d0e3d187428e4b1e8c39247538fce1d4a3a0c7e70e811cae3f3872a8f1720a43c5478390521e0a3ccc8450f311e7e42e879e900720744174751903a1d423ffc839101d1ca641c87288feb214c402472390a61c8a3f7c84f10551fb642788028ae71ffc2b945538fea154a3f5c7ef0aa51fa63f685528f5b1fac2a947ab8fd2154a1a0c7ad06811c4e3d5834080071c4c00147038e06000a0a0c1510281050e0a88142814b055c052419782c6065a0c9c163032506560b18194828b05440a248558dee27e2319c6f90c65210e37c88429047057c4ff481982ae257a400c2bb24dd1fe600791ea8fbf1be490a47b1802248423d7cb4b23b902d60af80b4815f057c05740b382be02ca058c15f016104ae0ad812a87a70d941e9414d82b205320a4c159029117de37e85f68beb1bf42fa45f38dfa17ca22fc36708bd11761b3845c88b70d9c22d439b86c60e6a1cbc363072d0e661b1839888c30d9c230446386ce118a1e8c36507a10f561b283d48da71be436946938df61a4a375c6f70dd51a4637d86908d1f1bec347468d8df61a320a5c15902951ba637b86e88dcf1bdc37346e58dee1b92371c6f70dc51b4637c86d08d9f1be436746cd8df21b323d4c15f12cd19ce04f86728f4b0c3492041cb83961e161a087a90ef321143bc47818d6a1ac23b1c3410aa6492c3d745ef824a0452213c7a5068110861a087b10f5d0e9e00a839c8723058c8c5435f890a20020d0c573227220620b4c4270ab21082060c02d147d013e027877b074d013e595804e811700c48c4404f81160e9c0278e131c1e1b5c05d8763177a027c37e86fb0181013e027855b0ada17bc21283a706ce022c04f86fd0df615a42b1835f07a60ff40b4800d001606841c841698116013c30683670ac615b41af855b0bde10941e983fd074e2ef437e86fb0ad2095c12e800d00160edc25285c508be06dc0ce846503de1cc40fa8dcf19c205841d2816886bf013c30685ef06ce0d7c2b485630ab60d2c3ef8259094a053422f80c508c6043c27c45ef874e013c1b385ee8ec7160c42a8e068e630a145a589c28c6b) (ReplayFast.packedGroup 6 0x170e2bb80511c5a01ec04f86fb0dee170c3368283103a207e5958e4a903b013c0768e2d0ac6156c34a84d309ee11548fb87d9082e44dc3bd8d4b232237aa397c77b043d170e07685771c5a01ec37c86f70ad2158c2ad84a10b860b1c35684f71626392a2e1ce470aee01ec5958e4b09a604de36b8b6280f7027c37d86f708fe12243358e4680ab12248cd405180aa0ffc56586fd0df6156c1a5804f017a105c0a68b0700a204dc6c18e531b5600b4097872f00f6231456086470c8a44ec06f407b9c9617642f4807b1c82170c2c2881e8e5f2b2c02780bd00aa105c58381371b0601446d5812f1c96156c1a5814d0dee012405d89b90b9201fc53d83cf103904de02a804f082e014456580bd160e156c1a5814d0dee04dc7238d771b3e1b5c016812f119631ba09bc055009e105c0288acb017a2c1c2ad834b029a1bdc39786d7009202ec2e385c90d6e04dc03f8d7b1b460f3c097881d14f51cbe02a804f082e014456580bd160e156c1a5814d07fe1bf437c8d7f1b4e00b409789671c9a1adc05d88c91586176439749679596013c05e8055082e2c1c6bf80511b4e04bc2ad834b029a1bf437c858312ce38f42f48ac280a3014454d4967809e02f42c185871596015420b8b0707fe027c09b8dcf1c7a0584572914322f2282c92b820d042207bc6f981f5002e259c0b64137817a160c2c38acb00aa105c58386d7009217a42e38dc300fe05840288573193204da583cd4b1aae354c36b8049017617a435b8d430b06353a581c02d239d2a6e27683d480a315b42b1857700aa0f3c1fe84630af2156c1a5814d02220144005838f009d265e34b8a9a903b15e42bb835d06a62b5c105846300a60e3c0054055959615e45838c51009e02f41e9805503d22b5c5c5855b0696052437e835d06b20d4c105804d00a602540058017053a265c66e86470dae46946ab881d160533762ad834b02921bf46e78d531be6058440e821119b9265e1ac834b053a265c09f4055809e15e42b6856303de33a402a800a9ac7082c0f84c51809e07c40f983d315ae33a42bc835d06a607c43e383d297fb11dc22f492387fa0f5248fc47f06f51f2e37e86f9124e248c2e3891e883f1fd48ef42e58c161be437b85630ab60b921d6c41f075a2cac5d38e4b0dfa1bec2b685630bd21f2a5d3c6bb1c952c8e00b839a8e97027c37d86f70e9523de04f859b8c1216022a6c09f0d7910ae2cc850107190eb620f804f06c61534595841f11ee013c21585990b3616841cf8e251bee058c57285731016458c1d6850107fe1aec2e98b39079207d4106803103d60b846d543ad9966166c02485270dda2c8c2818ce502c6301c8ea84b10b420eb43f88b39032e219c1918ba68a9b027c725854d0b012f6e1088b38974f191c3704aa78c06128247bc39f009e005c04f839911ee31444adc56d0ab6086c21148f7873e013c1b18017013e0e6c33085808857107c04f842b1c96153402786bd86c616022a6c5fd0c06390c33c8e468a03027c1ae83590a9910ae215841f0d76013c1b185008d770f7c712450187be027c2c085fd0c06387c33c89ec885710ac2cd85a1073e166404f86fd0ada158c1ae83590a0215cc8b183c507fe0fcc0278afb0a9b49841cc45018dfa15b42b183f3125910ae1d58ccc883f1bf437d86f90dda15b42b1855b0d2a23dc0248d63083e1a6434b86bb0d7a1adc280895b09620fcc620892d17b613cc27c857302160434076916314ae2a9c2998ba70856153470f442b82a6457c1e2802b0856491a5d3c6fd0ada158c1f9892d15ca4554533c46506e5256e37e86fb0ada158c3e5c3f3188d14066b183ab07be333220fcd6311ee012434a839f013e1bf437d86f90dee1bb42b1855b193e25644ad84b11b6613cc64a8ba70a4e1f2c5728bfd01da202c2e785d1085a14046448ddb14ce041c561841f1bc7181c3354ddb82a60be40209246883f1bb42b685690ab6054419287ab0eba050c0308423093e107c3d78ce922a1322637e86f90ab6012437d8c9f0ad227b432284a11911028605085529b671be437d86fd11ee327c4ad89591ac6027c6ed85810bfe2b9440585cf13da19e41ef8e1e9ac723dc37e86f91c3a36cc6b18c95099e38b40bc8de29ac71be437d86fd11ee36cc64f80490d2a158c2ad84f31bf6391c33c86451c8632242ff8d630c6d37ee2b1855b09e602f41d18e069b6723dc0248695013e1bf437d86f70ac6156c34b804f0dae391c05e8e2d09e6253c8bd91990c0e19ac6b9c47f08a923de6d9839f0b3617a4027809f0ada156c6b98423002a0e6c23f88f723be45ec41a91990c9a391c05e8c851c59193636b864c91ef058c47b821b1bd523de37d86f711ee17644b14d73813e35cc5c54de39c8e376e05e804e9b6f2cec2ea4db38bd238726cbc00d2425364e0b08d669b1f06fc0ca4b23873e1bec37c8be50b3e166c5914d7399d20e626b3c37902d91c7e02780bd0ac6156c279871f09e9358e2b1855b08ae13ca404d1d51011356e141825d04ad0b9635686ab05ca13d269bc36319d2002a697c16116f5340e54e838087cf0f9c8fb4acb8c122b2a40fc81f0ae605846814cdd99ba354a681cdcf1876375a680c6fb0df21bdc0b0857315ca1eec8bc837302e211a430a861718fe3292679d28702e111661ce845923ed33be8ed837c99d30d741a58015002e))))) (q (q (q (ReplayFast.packedGroup 6 0x391c33580bd08fe11f47168469119e21121dac18f0b0e390c0288585067e38e42bb809f0dfa1bec37b85690ac60ed433c8e470cd602f423f847d1c5a11a44a18844876b063c2c28e390dfa1bec4ab8ae50fda168c1c6c3ab19b10cfe71c8e1d0ada15a42ad841d076a2e241c6418f80a216142c3833f1c3217a40c784019c32387c37e86fb0df215b42b48563193e2f9433c83b51c4202f470b847d08d231da0c7c0510ada158c1f985871c3e161470c85e9031e0fb467f85770dfa1bec37c86f70b9a1adc71286ab080201442c28e190b0e387c2bb809f0dfa1bec37b86790c261844710866b195a2e740c08b40831f1bf437d818f188e2bec49686110b421fda19fc56d00a2158c1f98585067e12b61ef807f009e12b4283ce3d0dae2e52256c577013e1bdc37d866b08fe15b4028856307e616142c38569017a11f47148c811252211219fc3df067d10061038b48867f17a4024856d00a2158c1f985850b0e15dc04f86fd0df61bdc376818f188e2bec49682af0b42300419f8caf0b8630dc25685070dbe393433f866b109244b4617852f08021fc236fc2af0dae1b7c61582fb045230622e1c4650fed0cfe37e892d0df62f3c62341a58dfa1bec6238611186d063e37e86fb0df2312457e859d189901ee1ae835918f10146028809f00f6170c19f81f5031e069435b85cd16c638c42c3897b1b7d06960c785c30d2a01ec02880bb18fe1c242f48e29034a013a384c5c3031e014434a80bb18fe2b5c19f81f500f61bf437c89590b9e0f643848a8a831f0cfc0fa85c300f61bf437c818f0bd226e44ac91430ffe47b42e78ad587b22a2e0f883d5058e132435149b98b8601ec0c785e900921b5c19f81f5013e1adc2e687af1c9a161c6e7897b82c2450c572804f141645541b781ef073e0834674839907fe495a3d7c5e900921a5c37d809f0dee15dc335847f0ef6466c0b1897a8e0315dc04f86f70df619ac23f877b194237ba0c7c5c3067e07d403d8579031e160c2c287010d6e372c0fd8d0b009e07bc6748bba8e03170c05d86d70ac6063c2c1856900a211f42c2833f00f61bf437c87af1c9a373c234816118ee2b942e587008f5f013c0c781a58aee027c37b86fb0cd60cfc0fa85c30d2a01442b1855b0ef61ebc0f881a523ed1f1e05d86fd0df22e345bc47af8b0a1bf437d835d06b20e0c0ee85c4832308340f7418f8b8601ec0288577013e1bec37b818f0c1e1adc3e386d71c7a19b4141877b0322379c0b18c0723aa46448998d43082e1eba0c7c33f03ea170c03d8e3b0b0e370c0b081f1031e0b1c8a191ed05c21a8c2698d9a831f15dc04f86fb0dee172402486d70d2e38f40c7866a867f170c03d8ad515962a2c2e1807b15aa02ec35b89b90b0616146e5816115ca45e43bd833f02d92d8e71485831c612b56028807b0b862b544dc8ad716c638a42f485d10d6e38c42c38dbf02c22b948bc89c319a12d8e028807b0b862b544dc8ad70d2a15a42b1855b06ba0d641a9834b0b06161423e8e311b7e1adc0b085d515ca0f641f6917907aa2f840b884f704ba2c4e006812501a12b5e028880d226e1cec37d809f0dee15dc33682830cd611fc6648191232235bc69f80df082e0054899812d041a025a56acad70b861bec04f86f70aee26e4335847f00f61dec56a8b130ba617542f486b7167732846f385831bdd2c4e60f881095ab26e43bd804f15ae1bec04f86f70aee19b414185c300f6132434b84d323ee175420b880d15aa44dc6c591911a352b5e2e189b90d2a01442b1855b07b20f5427b83d3009e105c56ac35d06961dec10f89ba9373170c03d805113720f641ea869513722b2c63f86d7013e1bf437c85690ac6132456a8e4d0d6e2b5c2c2847d1b9e11a40b08c770ae617640278c9319d22dfa56bc6fd0df238f42f485d112b22cea56ac5830b0e38f46e7816115ca45e44e18ce0959701242e380ba93731bf437d89b90dae02ec35b8a8b0b0616146e5816115ca45e48aa816d22e20dba545c0490bd21bec37c87c70b0e370c0b08ae522f245540b8837304ba119431d49b99c6626e472685871b9e058439749b98d6e175440887bb08d20dca3e3c049017617a4545472f95ca30ac4058e3d0baa160c35b8e4c8b871bdc37c85770b861aac03d805107aa1f1c56a8ad70e5e394a3e3c5c307aa47dc02786f70df215dc3558579013e1bec1ae83531bae26e4335838f0f8e1cbe2e1804f23ee105c1ae834b0e5e07ba4dcc1610b860f541ec91f707fe014437b86f90aee1aac71b807b15ca450c8aa8a0b137207d40f7820d24ae39041b9858308d2393a4dcc161185639042c18d011c9d170e03d80510aee170c56589b91ca62b546eb816115ca0b840f8917904b22c1e0fa825d02e12b5671b86fd0df615a42b185870b0a11f47278e4108d217a433c8c74959701442b1855b165613da2e1cb2b00a21bec04f86f70aee19b4141877b032237dc0b18acb0b86355a565c09f082e00541e9839907b229ee1cf928480f701ec6bb496782c6170e8c9919080f7014471685770df61bdc2b4855b00f6170c6cf89670942391c4dc8e4b0dae02ec647894d23be45ec41a91990ca61144141861104ae09ec72149b98aee1be437b8ad492cf170c6cf857700a238b403d809f0df61bdc33682830ef637ac0b1917b0e7e466406f8455025a132440ec2e1022d) (ReplayFast.packedGroup 6 0x63c04f856d0ab60d741ac804f00f60e6421181a503de086c0ee41a5871a16140c7804f00f6027c1cc84ad06ba0d640fa81dd0b0a013c03d80510b0606dc4ad81a51b26372a0d2c56d00a2158c1f983df00fe06942ec85a0834b15b4028856307e615e437e86f90a0e312462781a48b430f7c37d86f911da2db45b58ae50c222f52256c38d0b0a063c0db8dc702c212b40fa8d66895b063c1c685850ada01440db809f0ab6013c03d8399084607bc106821b167237aa20fc1610c260eba1c6c18f06ba0d641c6858703cd0f5e0b083af86f205ba1c6c0510ada158c1d783f3071a12b471c438d87ae063c1d7817b036e16841c68577013e1bec37c86f7083e19e4723866b08fe17b42b991db15d6381c05e8cb71c5917b647e8613124d107e2d48925083d16861eb818f075e05ec2b680510ac60fcc2f483df0a0f1bf437d86f91892311c3098b9887af15b4028856307e6063c37e86f91c8617a41ef8049125a312402785010e020ffc4bd43afa52e063a19fc95b03dd0b962688452831f014437e86fb067e141c2f483af031e17141ef8e18831f0cfc1d783df073e0cfc28383af0b960b942f48709009e063c02885770df61be46dd8e1902c2160c70f89430ae6301c3dd876d06e205c423486151c2e31ac1c1845e875f141c19f85e9031e014437e86fb075e36ec70c816114f617121d7c2e50176141c2ec833f0bd217b4384804f031e01442bb809f0df61be437b86ed0ada156c1d783d718662db457e8c4d1262108c1c1808d055e19ac61f8aa90c8a12a42958151064a373c340883f109648ec21086e103f21cba1d7c2e500a21bec37c856d0ac60ebc1f98c4c875f1bf437d85c505ca014437c856d0ac60ebc1f98c04875f0cfc28385e9031e370c0b08cab05ca02ec2ec85eb0e12013c1ba80510dda12c41d7864122862cac3e88e41078a1b6426587ea875f1be42b685630ab60ebc1f98c3316da2bf42118085003e26da283c2e50e12013c19f80510aee027c37e86fb0df21bdc2b6856318ce141c33583830b8a2f9470c83df07e63122283c56d00a21be437e82e501760cfc2b183f3189227b436b89b90d750f5e028882685cb1c24027833f031e01442bb809f0dfa1bec2b6856307e60b941eb85890b8a141c02485a107be311c57d8c2f07060e1c61e86451b9e33840de86df1be5168604f86fd0df61bdc335838307be30ba283c39f0ada01442b183f30aee027c37d86f90dee15a42e3807f0bb2141c33580bd070611f45b28ac5186230b40f486110d5a1c0472745078b92171c2b680510ac60fcc03f87af1656393c3fb8dd687af15b4028856307e60cfc2c183d70bd2171c03f8507067e0f5c2f485830b8e15b4028856307e601fc307804f0aee027c37d86f90dee19ac05e871f08fe2d8c3558e410d2e1dec59d43d787ae1bdc37c85770d561324172856d00a2158c1f98709067e0f7c37e892d11a90f5e024858305ca15b4028856307e61c24027833f031e1bf437d83d718fa16843d7c0510dae1a5c6e789ed02c223521ebc0490b0615b4028856307e61bf42ad80bd09e60f5c72083df0d2e31021ebc56300a2156c05e84f30aee027c37b86fb0cd601242b683f30dfa0f5c34b85a18d76311c57d87e90b420dba1ebc6fd10b63172172c04f067e01441eb80bd05ca385c71286b71c3e160c3d78e1890b70e0c58a43d7867e0144710885b0b0638642f4804907ae26e637b86f90aee2f3242dc051031e36ec0b0833f0dfa1bec42d42e580a202f4172497b9c9e1bdc37c85770d56132435691430fa20f3417380311b451c0636b86971c9a02f43808e3092af00c41e648d5a2b60f12384c0510dfa1be42b6856307e61c2403f88d50bae3122384c70907be0cfa46ac33f0ada01442b183f311aa2d2c1ff804f013e1bf45b4892d19d229ec1cc47e9925a4a0a3e3d2490fd11c265a583ff009e0cfc02885790dfa1be42b685630e1202ec3e385d719d20fcc62483ed177633fa4a1c051031e36ec0b0846516f524a604f839919d22aaa384c33f00a215b42b183f30e1223562eb91cc8e1301440c78dbb02c20cfc37e86fb0e12216e70f85890b8a0e7c94285cd0fef05846038ae50eda45540b8861706e11c26028818f1b7615b42b183f302c20cfc37e86fb0b06386438485cd15f6311c2d092848e1301440c78dbb00a2160c70c8161180e1db44e18ccc867f0cfc02741a1834230ea36fc95b03610ed62348370867f063c6e381610ada15a419f85831c720ed47238b2b1c961b5c1dd89e28c9b005c0d945c398d219321dac577013e1bec37b866b017a11fc7168b170df61be442d433f831e371c0b086fd0df6162472185c5073e014470e85790aee2b948aa837106de119423483e11c5a342422f800d2559063e02885770b0e16140c78e431c720cfc1da85c30dbe11942348e2d017a117c723847f0e1245ec41d89b104ee2b4a384c6fb0dee235236fc587031e161471c8051067e0ed42e186fb0dee15a42b186df08fa004405e8e470fee1c2457288d59656258c36b8e4a8e13161c72191550fde187412e87090305233e46a8c628fef063c2c2838d1c711c260288e1d06d60f841038d088dbf161c0c785851c72014419f83b50b8638742b6856307e61bec37b8c3918f60f842ec8d0916fa003c69b45c39c8615dc04f86fb0dee15a42b1859d0cf2)) (q (ReplayFast.packedGroup 6 0x30e03d8e4f0c22013c2ad834b02920e2c1b180eb0ac60d741a984f305c20454061800d22fa082c09d41438eb6047a09fc55b069605240a68061085615b42b183f90a1e03b403d804f06c603ac024835d06a645f408f820b0eb21d6c38d885f0d8e1844309813b027e02d40d2899b0a0e2ca401d8818827f013c1b180eb189d04ee2b6856307f201fc02486fd034a063c59941218242206438d8758817715b42b1807f07e60e1a050c04f00a2153203fc81f00f7013c0758049013e15b42b183f300f602ec03f86d71c8e02f40508e2d1b8e133c0b0813a8177012402784010349028603d804f017a45ac0bc407b8ada158c02780bb07e6014437e809f0df60d741ac85bd0d2a01242ad83870dae0f6c0ee807b13da069405e84f3050a133c103817c80f70f6c2b68563009e02ec1f983870dae014437e809f0df616ec1cf85bd036e012434a855b014201ec27980bd1be604fc3da87b7226e1f440ca8b4b078902861ed856d0ac6013c05d83f3070e1b6c36c80510dfa027c37d85bb00921be4376835d0696132c26a8697189231342ec85eb0bae2db4619821f011a0e0c0308aa9187e05440a184a901410f6e2b6856301760fcc1c386d7177a0f6c3bd8dce870f2b2c03f417d8dfa1be41c38b35168e171c5a2407b8dfa01fc03d817d188207a42ec8b6687b7058405d80510dfa027c37d85bb073e2b3c024438783ea1bf437c913d00f50cfe0b0928283ff058c5e1417982ca012471684cf0ac61a542ad84f3017615b41f986fd0b321be42b48e4308fa11a461a8c7318e20f841ed81a503fe081c59f40bb809e0e1c05e80bb1c8e1404024856d0ac61b5c0bc83f9034a01fa0bcc04f06c603ac005800f067d02ee0278387017a01441b1809f017605e431a8e4c82f314042f481788bdb070c0ca40bb8d6e02ec0278387017a140437e86f90bd21b5c4ac91430ffe27b42e745a380220622280c04f070e02f471c8e3d0a0227ac71d4501809e0e1c1b18051013e18d209dd1430fa245ec8cc813b07890e1e1c3842b809e10061b180eb17750e2e027836301d6002a1c3c5630d2a156c27986f7070e0e2c200816312aa37ac36b877b1c8d10060248d09005606948af438b8ada158c1fc804908020e2c68344018ada158c1fc8049034a1bf42f48c40871700ac1f283cb1256456a1c3c56d0ac60fe402486fd0df20d741ac83530696133c7148e2d17c20f9403f86970bd23122142c3df1c5904fe02780bd1c8e28fc024413b87fe35cc1ce40eb809e03ac028809f0dfa1bec00b813b0bda0e3c1c585bb0b46379a09dc0eb002e0054695856d06ba02cc2ad834b029a014404f86fd0df60d6414e8df302760e3c1c585bb0a02379c1d6842b13c62b843238770827703ac00b8df306b20d2c14e80151a5601244208409050903ae0248051013e1bf437d856d0ac603ac2de85bb009e00541c3838b02760fcc2f6813f1aa6391c4f6821108122d9209fc359069606342f6829d0e6103ae027818d009215b42b4855b06ba0d641a58015240e053405981e508020e7c1c3838b0bda0a74075813f1a2e32ec6a981c3051229b456e80d513b904fe1ac834b031a17b414e813f15be19040e18ce1051232fa320ca71160201ac4c8413f86b20d2c0c6829d0ad2481c37d813f0c8232fc6bf81c30c92233a320c28901b2035c67081c313a504fe37e86fb08122edc56d859d177103ae1ac834b031a17b414e855b029a1bec1ae83531a86306c71e8285051204fc07586451345100600a81630092100405e85ed08fe19046a18e29159200bc72084cf24e919060c684010bda0e3c2d1c35d06b2079449444018012014404f85690ab6100457c84a0880300542ad809f0ada108c1ca40499c3a012470c85e900a20eb437e86fb0df215b42b4856307e6100470f83bb18461f2c6488c24880310048b58dba8803012470c8051075a387437d86f902c2100470f85a30ae61eec1b783710b9a1194588840a8b47100470f81611c3a012470c85e900a20eb45bd86f90df61bf42b6856307e6312470e805108ca18dc2ff85fb191110060b08e1d009238642f48051075a183c2b98ae50f761fb41b88b0d0b4618440db8400809301245de8dbb02c2014437e809f0df616ec1cf85bd036e387437c8c070ae61db43dd816d02de0dbc1b8825d0b961734232863b193e185470f4049809e377c0b18c071bbe1bec37e809f00a201242de81b70b760e7c3208e2123aa065c1448d6a8c83058c05e8e17180e15cc8ea87bb032e0dc414184690ce6387a024c0511c320eb46ef8e1d0dfa1be42b1855b06b20d2c6b592730bd201246128641053a2cac05e8e2509e61a5c60e46418dfa2eb4144874b1c4117b604f86fb0dee378a2d0cbf701e2298a256c04f06c6014404f838d8c02160219fc35d06b249cc0f389e2831f172461b417d8df201fc6218699169901ee37e86f9164d01462bc818f00a216c4919807b02fa002a0d2c3df22ed01ee0c780510b624a5a028c18f036e01440d2807b03ea05dc6c98dba80f701442b6856307e6013c02881a51c3a063c0db809f071a33fc2568dbb03f605b48bc85a100f60cfc1cc45a180a2377c0b18ae4895b014470e85870b0a05ec70f8e1907da17a4283438d809e063c028809f0ada156c1ae835903de33a41cc842312b6021402d800f03b906961c6858500a2) (q (ReplayFast.packedGroup 6 0x6ca438c017073921be10281f087f7237449e85c9127d0fde1fd856107ed171e2e3892d11b61724498486d951e017a2e3c86d0b96171c474486d91ca17344ac486b8cda19d425d86928e4b1c943de485b893219d2420c3a506dd209e486894b0c96258a412c4bd240d1b6e034888e8347068c0f783010db608fc028481f89d62c92180c1f3060207ba404c5430dd11fde16b8127824e043a3f4c16102c6006c15687858f0a071a3f3c449048e17da3efc6d70ca51f2e25c82fa8f5f10241e647a7a40211523d1c6d712a91e4e3db87d124f11dee464869911951d2e2ca80170e951dc60f783270eb30ad437e474b83620ad40f983270e031c040f9474786621cc62a0814c8e5f069c0f947298a76053238fc32b02991c2610c81ea8e0307bc37ec23d0602014237dc2b500a11be60e9858f0b811bde454803b11c91b6e91181ac8cfb08040f74673802619ca1f5c35702be05641a8835b069205840b183eb0db636bc2b68005001a0fd46788d1f0cfa21d43768d85025e3572376c15902b61b7e170810e8db70fac35dc15b02ba004406543f582be056433943eb88ca15ac1ab815f02b60d442b7856506b60d240ae816107d61904678800d00b2032402b83d904f607d41b9847d1b921f7c6e283f30f6e18343ff85d50d6e374c27582e30d610fae1fa83eb0c8300440ad815d24110fd6019815f02b615bc2b2836510d621b41fa803d10dd0fae36d864103ea119435d867d0aba057c0ac815b0aca05740b0888110ea21cc43883e107d636e41ea8c4f10f60bd415482610f2648ac3ad8747023e221407680f108ae21f417184f68db705840b18daf0ad6057c2b78013002e347c6da83b719860e9404d887e8d7705840b18daf00020f641b987b70e52010c33e80131a3e026c661467d82c2058c6d7815f02b2330c04d8d1f0ce7086c047464180661904330c5650ade0ff2320c15f02b6190446d8877007a2272320c15f0c820104322c03b110119060af815b114600fc4394635801a015a308d1a708a516c624391c28b5706f40ca8b310edd15c60ac815d228a44dc1c0819701ae03644e9456d82b6057406545698c1a117a2b1d1db100d156e2ca83988aa312dc2a6c53d013d141e3058258821b0cac29d810d029114060b1928289c709e412a44cb816a08e40f744ad8cba2d52254c4bb0d21120625b8457094110ae2a5854f0aa21a6418c8c18883f0b0c3d144018a7e0f8e19986670dcd0f761ee803d0082264a1eeca2d007e25d21edc24701690eb60e185a91012065a1c5c5b10b550e1e00680c886c313ac1ea435d83de0ca40f843598a261464230435380be016411f80b28697157c094847501a2032c15e9206809301245f7433f80922dba181c04909c50bee0248824850b01243f3417580920c0a04fc0490ae101460248360809f00b463740498092013c1b28051013e46b205ec3d901430ffc1e9404f809202841ae834b02ea013c10f81ef0ac618342ad89bb09ee0f5405e81f30ad21e94127917e809f02843068049009e0d942b1855b082e00548fb83d309ee002c17080bd03e1069616381f2831f17442e781f515a905d60278017009202841b2809f0ada15a41ae8353001600340c781f104162ef40ba83bb036619841cd418f809e005c02480a106ca002c306800d0ada158c2ad82e109ee248a0bec5a1157904ee0798a4c81d7009c38840bd8ada158c044c05307f9020e5ac8b5b0d2e2d5a03fc00f00bd01ee1b8928702dd012603d80491656360a024c04f06c61bec37c80890092020c03f813b191901fe041804900fe05f4044804f06c61bf437d85c70276321a051c533064a498a041c17d00f62e9a024c17d00f62e9c0be8083091201248c78284810711fc03d804f0106120405180bd231e394a051ce37031e38ca041c07b08fe069402780eb013e0e7403f817d159614ac02483e307ca0f7404486fb0df21bb42b6855b0fe21fac433871b0dc20cf419283230846018405180830b8e2e3c04289c481071bf437d8ac1010627020d2ccb31962063e04f86fb0dee493209dc051013e15a42ad813b154e16020becb2b01121bec2b6856307e624bc53d807b00a2027c37e86fb0b76300c1d68e4081130224256804f017a181c04f86f70df619ac23f8b2b00f6393c5d38e37017711a43d3408981760224256856d0ac60fcc03f807b00a2027c37e86fb0df21bb45958cb31ca6393c5d386790cfa19ec72085bd0b7606dc1cf8ce506de1ed43dd87230ae6008c49888bb125a08cc21a86c10d7e14cc192876282f30cfc1b9413fa3be1fd4586413b80a223da084c4ef0221041e5068a7901f229d2063c3c118dd02261c5856d0ac60fcc044807b018e2e9c03f807b009e0d8c07586f9001a45f40838d131bae07ec59b40c78ab60d2c0a4810701870b9c0f8408982760bec17e80c307160224413807b018e2e9c08440c780a21bec37c80c68277014437d86f9027e0e2c41380c3011204ec063c5fd0c72031c31b413b80fe01ec37e8ba714ae1724084ca2f020f013c1b180eb06ba0d4c006927e811302241c540c38ab60d2c0a486f90dee030c09d810702121aba09dc38b104e01fc02486fd06ba0d4c008800d034a082c52b85c9145d030e1a5807b009e0d8c0758051013e1bf437d835d06b20d4c72780c3017a394c33c8e410b7a06dc20f917d2441) (ReplayFast.packedGroup 6 0x2a164f784ed1bfa0e9466749ef9b1a0e9466049cd82be05640ad805700ba00141e780908ae315c44f78d33005a273253ec25d019128ee0af815b131d27be2b8815f02b600ac0178ce7131e264e2b7856507e5263e00680588ae315c42ae815f02b2056c2b7898f083a0244002805913de00ac01886de931f15c40af8159002a023c1fa8993005600c436f835702be05640ad835b02ba1fe402e81f503d2043c66081dd1b1236146ce81bd07be263c4f0801d16a5269e1d280388ae3057c0ac8571011e0fd44c9815f02b202441ff83d90992269a4fbccbd037a35724c9c99313df33f401489cd8dda36424c9c15f02b61fe46dc8ddd041a332c0de81950ede45e44c981e90c69264e0af815b0ff207c40fa89928ae30f640af815b0992001400980150dda27340f881f303ea08342b88d911bba332c0148cfd0ff216ac6dc457186ae057c0ad835b005600c46ac8ced1b1233046c687f9080a07746c283c5037a15c43e749cd86ae057c0ac815b06b6273401580311ab233b46c48cc11b1a015c3fc81e903ba361404a81bd07fe15c43e783c4939b057c0ac815b1b2200a467e80570ff207d40f4809507fe27324f3c6850c7127361ab835b03ba37746658df91ad236e44c981bd0ae21d924d3c00111a9267600089998d6e36da4c9cddd19962bbc6dc497f82be05640ad808f012a00141e7805892eb047c0a0875d0ea925b60ac815b0e4b04446ac4039801a00e2240c0e508620db2031c60104ad00e60af8159007225fc4ba896d151212044b48a6f033629f4002808f19ce01941ab835106b60d240088cf107d6056c0ae89928073120465a803912ea2a14392896906920d6c1ab8351002233c41f5815b02ba018c4c9c71100061dac3de8b148e4b25b40af899d134e1c9412589988e4b32d44ba8011000a056c0ae825d019a11944c9872506e1264e1a4835b06ae0d44678815f036e0714682858f0362059c0f4899292d3006c65a448182ba056c4e6897512da05744f4815f12d205644eb8a3b13ce06a44fb80050aba33ac14c8d0d162e12044f74b1782ba27d41cd848d19f527be0ae896d13d205644eb815b019a092c4f78a8581e21b7e0ac815b0dbd25b64ba80050ad615740af815902ba0a0c6758a85041a2c5c0db81b3196a164c2ca8d0d094a33ec246896d003627d2542c00502b215ac2ae835702be15bc1a4920f036a023c67d858f0b26339c2128d0d094a1bac348840d18122a146084b1780222c5c65a406380c62c9c6734b1786920d6c1ab835119e20564675897507d6056c58b872300462cac0b7876b16521c42595c15d02b233ac1f5815b04ba033423283710f7a000c594cb2719ce019c06086df8dbe33b2593c00507e92c5e0ad815d0eca1ed458a4a3588ca03324bac35702be05641a8835b0692057467b8975196a004467881bd131a29bc4ef8a3b162e28d40c94b1782b605743b9876f0f7645e458ac37102de2c46232825d019928ee002815f02b228ea4fbc15d02b2275c0ad811113ee03cc6764b0182be057456c89e90036267251dc20d00d2023c673497586ae0d6c580403986ae057c0ad835b02ba25d44e6801b145200e451d819b160300440ee4a3b82ba056c4e68159142a28ec51ac0d319d500e60ad8159142a057c4ba8005011e28d40348ce6806f057c0ad8037007225d257ec3ab0746331a57dc60b05aa1ab2042c43d01092be615d82b30365201e1d5867906e2201c2d44ae184ee143213fc20504fd2616269845492db2614069896c894f101c5d74429881a0e8c1be40e7856212d407384290149128e253855709452b7e034832102892b7615a82370336079256dc2b10cfd2b5e2a3814c95ab477c41a865295a7134c2294acb86ca2eea564c4bf096e0e6a562c595002e13ec27c8537092a0e72560c5550ac2108a555c3d5081e10541a9851709ed2aa62288aa7a34e0dc2547c3330a7e199c3754633861618ca403c7bb100d099e91882669517105c1e94a7b8bf22e9492d4a798b2a005c2ad839d09720eea53ac23500a129c62c9921c94db121c2284a57824a043a517c1b3065e28b6159804893db081c0f849eb8d9a1b4c2aa85150dd61aca4f1c7b100a127761dd839a93a70ce42a3814a938b119406748f58a2a1b42477c3330dd1237621f922907f9220e47a8069118921e643c88bd11ba21d243cc8ef10f201d444148ef80d2237447749c1825603324dcc1f103e6081410089a384320142439c58f03a6161415f82b910e6062244ec2071139266e2c289918b1648724bdc81710191d862c38760913b07bc0f8835d1139021611c8085016125761d1836e923324644ae869912b1256e23487b292971a6434e8952927b0ddc22a492d925a252c47a85dd1279252e2ec85d711dd250e29c86a90dcd24fe19b832d03e524b64a0895d0bb623ea494c941119601ac4474927865e488a492c6af12471acc2fe86d2921b0f4c8fb8399073a1f2e29a87ca91bb01b403588b2913b003c1038719113a23740c547ad8f5a1b1a47ec4cf08a5239600281f103de061c0c588cf05fe239246ec2ff11b923de0f881ef11cb0ca446ec23700a1233e0c582bb030d22a61d5836e913b081c00787190576062a43bc877111a1724444455b802e156a392c7250045221635b888191d222b401d888c90ff00440c1487d83a6163c0c38873800a)))) (q (q (ReplayFast.packedGroup 6 0x2ca616881f093bb29f44ee4b278a2e04aa592c54102912c8615f862d0d252c5611f80b4956f00b40014ab582c6000a53ec39b08720e72529d29b06f51f6e4c284d30fb528261ea8437886e47da502c7f50ec92736204916692d31f541e646fb85c2004413b825304b215dc4dd81f1031208d419782050df51d6617081f08eaf151c37346df843a085c028466184b20acc12d45718aae15641ce8757072d1546193818b0eb2282224ec031080a44d48ac8d0e81f710dc30483590c122c942a8846080cf450c5059256806b00d42b8403783f605b201ac4c901f600d41e78067093a0ffc01b449d87fe057c0ad91c3090e127402c8cea893b0dd42b5856f076e32f41d28660806f470c24383750ad615bc1db8cbd074a00da1dcc15f02b219ca077c489026d01ce14c8b6080cf01cc01a83cf151628ec0334073806a0f3c51d8cfb00522812032c065004e00b4676406599ce00a468c403580ca057c0ac8091002626741e983d901f6056c36f8969006a1fe44e681f515fa0dbc3da914506fe121c6b089f700e500d64b486df0ad603ec2258065133a15740af81590122127c1ad849d06ae004c0f2856f077203bc3768cc11ab20ea4243803492d31b7c032815f02b20244009899d07a60f6424e8dd912d203bc502c6ed1b1925a64ce8cc702be056c3fc89cd1b6a07d457e8b16806b057c0ad815d135e27d45298af1006a25a24c1c27914111b7e032815f02b2024424e80131bca334c4ce8e0107a60f640ad86ed1b3203bc3fc89cd1b8207d4593406587a60f6424e80651a82009c68289830dbe0dca0d2c20d0349260e3dc919901f6132422986df88ca056c0ae8635801a032a032c06500cf019c013802d0dbd019e67380290dda3462032c3d307b2057c0ad87f900ca347c033863516a6071465c4635875632e2038c56f0ad600cc1dd8cb9075600e2033c15f02b607d431a406587a60f640008065250a0eac66b406580ca12742b7835b24b600048a18a0b02be05642f4925700e2019c4c44661806e00e224ec36501f6112c2b5855d069213243308983093a128458a8b210b1e16343758a7d091211543ec9145140a2ad41c28bb50512376255ac56f06b617dc24485d7140705640ae8bc1156a034c5014a0582b205745e28ab701a6281253ec0011aca29f48cd4b2186ca260c1c6c58307192c562c1835706920a743009218950b087c8f9449d893a354401686ed1b491276225856b0aba0d5c0af81590ade0d240ae899d012212741db8e0d19be004c53e83a5053a35f45d58a9f01a627d24c1c98314f129f624284871af9260e330856b06ae1a3c1e983d91306057c0ad87f90ad60d5c0ac856f06b6267433983b703ba17dc2e2466187a60f641b280fb089615ac0ad856502ba1b0c330847d1306273402980ca9307260c6a6802d0dda36824c1c0fb0992256a039cb531ab901960af815900de01cc0328982944b0e7c0db85c081f715c407d8a2514f319841e94a258ae228944ce80fb00020ffc53c8cfb196a0e945904a798ae20f3c0148571144a26742b5856f076e2a1401b4a258ae2289401480270f81289607d857119ce00b458a49db93be0354537403782be056c01b89ad006a2942077c02919ee33ec682856b06ae05640ad856f06b632d40f283b903860ea451480ef14dd26760af8159002a105c04847c19a7613b468c45ab832a362222cc15b02ba29f207dc5ab02be056c3fc80fb1a7636f466784591bc218a60de8bda88b315c44ce83651b2d03ee4ce85ab0ae213242758459005a351c0168d5506ca15ac2ae856f06921ba43148d270b2a03ec6a8860509321604591866b0b5a0eea07dc15902b6000436b81c101f603d451246298aba0d243748d5506ca0d6c000818d043e07cc16381c10ff618346a88d4d0b2212642c0845f0c5219aa22cc57109da16ac0af815b08b21f041e7898e8f830d5c0af815b0ff20d6c0ee8cc11b0a0f4c1ec8d89037a34640af835b0692057410f81ef042207d44ed898b003a2c5a22cc57109da36742758da9133a0d942b780010992005c2ca8a3b079e1f0422c8a7903e216042c182c70ff636823e0c01706ca1f024cec5ab133a15ac2b8815f02b615bc1db87f900662ca469d8dbd1c56333c01683a51b2a00e4278805900ae38d41ec81f506de2c5c5a987b71bc206dc0e287ff1c4e174c2ea858f0bce1adc2df85831c5d2ca62d5899d0ad615c40af815b0ade0edc3fc803309d62ca40168d1f1a8e32e46aa83a50072016402b83d903ea0dbc58b8b530f6e349c0db81c50ffe35042e985d50b1e179c35b85bf0b063532594c4ed09d615ac0af815b0ade0edc0198d851b3a36a45428cc10072016402b83d903ea0dbc58b8b530f6e36240db81c50ffe36642e985d50b1e179c35b85bf0b0636824cec5711a5a37f401684ed1b1916ae2b8815f02b61fe41b2815912fe2734106821b03ea2ca42758a3b07b20f3c0488015133a376466385ab1b6926762b5856f076e0d5c1ad81dd0bee07d40008b3319ae338c65e899d19b62cc457e8cd30b8a1b0c33b8cdf091a170a599c3a5166300049424b2ba3b205b2594c15f02b600cc2b5856f1652016454583b71bfa269c6674b2982be056c3fc8dbd12fe086c6f089cd03ea05641ec83cf012200546678dfd164f0e9458bc1bd16a52c561ab835106b60d245f084ed19d9) (q (ReplayFast.packedGroup 6 0x189c5f485a10a1212bc3d6412381d215bc1ad86f501eb17dc5f940a781d2152429580f502ba27cc0ad8a4702be26ac0ac8a93010615ac1ab814f06a215941ad834124b20db439c922b02fa4a343bc8bd3051e2ba400d87f317d2048c36986930b4216642d9850f0d9207345f98165086a17240538b2d0066082a147c0e90a9214ac07a815f1356020c071828f086a2fca2a4c1591526056c192831d0096196c5d4452b82b603a4523815915260d442b282f505fa2e5c3ad85a0851f05744f9815b148e057c4d58159152615ac0a7834124b248ac946817d17a6107c0918be90a1212bc51e876282fb48ac259884a8247183c31285a10a1e1b1a07ac15f135608bc1198ae901c62fca074c08302be05640a7815b02fa154c07882ef130e03a42a4854f0a9612bc25584b3096a2ac45598aa1157603d4083804b02460a3c210822f046629cc4538ab8851f15ac0ac82ad055229cc543862d083d048e2b5835702b221a443086e10c861a3c30786250245041e2ae83490cb21baa07ac15902b60c4c18c8a8d0cb6012a074c1590aa603c40af898705de05f40a7815b01ea29cc00d822f055a0a3c02589d515721bd421a833b06262a3432d8abb0b3a14c4156822f003605640ad835106b600cc01d810701d2082c3a481650e3a293a19dc2ad0e350a3e0be82ad02be0564078898705de053c37783190e3503d60ac855301e2057c4c3817d0106053c0ad83510aca211c07a833b054a0ac41548a8d15762a1c0718ab9086a196c02586dd0c861974559852b0dc2219c3f8828f0eb7189c36946dd82b2056c078865b0096057c4c3843505de15ac0a787e316aa0a3c55e86af0c1e3944363885f0dba1fc232dc55d0692196c37540f58aa603c40ac88c302b603d418a831306322a04546804b03bf077c218c55d069210c20efc19b0aba0d5c1a8856506b60d2436886d30caa077c3758665105d10c637586bf0dd103d62a980f102be05644c3856f06b603d411985f71571048e3638abc81eb154c078815902fa057c4c3814f108e0bbc1b684310682212c3ad80f507d6048c58f48a78ade0d6c2db925a90970074074484782b21bd43798ab901c62aea362c15b02ba28d22a9c15b06a215940ae855314c61b4c36286270c4a033238dc01b045e2e42362c56506a2056c2a98a630da21b4c2fe860f02b2287418b815f12f2229c0be856f06b6298415884b50d8a496c52f8233086a248c42582ed05d628c451b86310b02272c515801b0b3a1a0c42382790e36082c01980a693970d5c1ad817303be067c0f9484b82b6057c4bc8233096a0ac4379860f0aba053c1a4842110962762491c15b0aa6298c2b283510fd7248c36846c582b615941a886d10da617f445386b30cab15741a486c30dd5154e0ac815b143a0c5c0af897902fa15bc178865514c20ac425a87eb0aa616644e886b50d5e12d415886f10aba053c1a4842110961b122a9c6b5056212d43f586af0de2056c0af89790aba053c2b7835b0692496c52f823308420d04425922b0aa61b164e586808aa7218435a86af0106154c36286791c8a1afe30186b08aa7056c1ad856f24b6297c425815f12f210d425a82b10de2056450e814f0d7e154c51ec13301c91afe25a855d06921afc4eccadb1397190c37547eb82b60564041855d0ade0d6c1a48e490fd61b9c02589d90b32496c4e549d982b2056c50e85330de2057c4bc814f13aa297c119843508421d8c42586bf0d0527562b7835b0bed1fae378815b02be25e40a7856f0c861fac2cc8681109610844e8c22b046628c45e88a5e8fd7020c724815b0ade0d6c4e846558d6a056c0be80830ade0d6c32a86af1c921fac4e8d25b1c7e272e2f48a5e8fd7020c0ad815f12f2338c00e801b14aa16e451546558d6a15ac2ae835706921954373868f0bfa1ac232ac6b502b2056c50e817d0106195432d8a3d01a61ac46c040838aba0d2434a86e901051b2e0ac815b152e03cc525413b82b2056c09d45b582b2056c0ae89cb01e62752147c0f10a1e2af20bec15902b605744ec80f113a1038e2b7835b0b6a496a041c56506a21a54368815902b6012c0be8b41148e2fdc28782fd152614cc192815d13e6057c4d586ef0aba053c2b7835b0bee2fcc2ec8233086a175c0418be3051e107421180610d961fac3d587630e361d7405280e302891b2e25584b317d60e0c5e9428f8aca0d4434a86d102fa2d042b7835b0bee2fcc2eb815f135608cc2ec86d702b22a4c0ad8a4717ee143c17e8533064a05744f986ef029e0d245a2860f168e087c0c686cb15d2066c5d480d3054a109c3ca828e8d9708cc00d82ad0842072c43085e90d952d1e0af89ab0ade0d6c2fb8bf30466056c52382fd122e05744f9815915260fac0a78061133a086c3af8b470bd2301c8ea91331bca1b0c6f84b458aca0d4434a86d102fa2d045f1815f135615bc1ad85f717e608cc0ac8a9302b6291c5fb82fd0a660c940ae89f30dde0fac2ae814f168a1094030821b0ebe2d1c35b8c07191637b25a3ce051bd22c1406a8d748ebf034c152875f02892d1620b8b450d6e351c0978d74968b35340978d7882fb05640ad869d0d3205f25a0c15902b61a5c09dc13b15312cfe356860b04b6141c1998b3b85660a7259bcab50f920df259ac337043e164c3754b33846a082a598d035025e3e02169c2d304b1) (ReplayFast.packedGroup 6 0xbb401d8ca50bd619ec40740a78ade0d6c2fb8d9d07d615741ab83510aca0d2430185fb0c0a1b446d486e91b422f7c35b84cf192a32742eb88d4814705640ad8113009636741f583510aca47dc0f981f107fe0f5410681f507b2028c3698da1014e038c30189991b51038e0ac815b0226012c1f5855d06a215941a48da50dd606844928da8814f05640ad8113009636743588da907d62662051cd9d07b207c40fa81f3041a0ffc1b2855d0ade028c6c4821b084a165405385810b0636642f4925712f6174a053c3eb0bfa17ec6d481a11b49028e2b7835b07b207cc0f885650692063410f899d155a07d46c28cc113de2c5a041c04b02b2056c089808301c6028c05383650aca0d443698d9d0bd219546cc40a782b2056c089804b01ca09a405340e59b220f7c6ce40a782b2056c089804b0146367435a83eb1b6d028e07180a70aba0d2405140e381ca029e025815902b6044c2ae83491b52029c37480e30d361a6455f40e3932e2a4a053c15902b6044c0258da90aca0d44368855d06922af454c869d0dd22b1a036c20d02be05641ff806c8107012c0ac815b02260d442b7856506b6020c3688da90bee2a5455c869b1585020e07280a70106012c0ac815b022615741a486eb0c061e046ce815902be15bc1ad85f713121b540ad85df102a202c2e785d107b200f40fa805d19d9029e041804b02b2056c08983510aca029c492856f06b617dc1ff815f02b226240718a8300db025403640e382b2057c4c48ab90daa367410683ff02be056c2f088151016173c2e883d9007a0efc0fa83d100ba3c32053c55d06921ad4053408382b2056c2b7835b010617dc50f408382b2056c50e8a130226012c2ae83490106288c34d8da9014f1abc051c6bf0dd5020e0ac815b0226012c6ce85e91b32226c1a885650da21b4c32a892480db01b468c404b82b2056c05180a701fe03e44ea8a1f113605744e4855d0692039c074804b0dd6198c36186651436284406b8d750bd235c2025c0e90c1e039c071815b0146029c07f815f02b203e44b889d5143e10d411986f502ba272404183eb029e0d442b2804b124a0c643688e49144617a428182f10d8e38fc42f88610b1e16343f884211bea384425584b3055a0a9431140e981ce15ec071815b0146029c07f815f02b203e44b889d5143e10d411986f502ba2724041856b06ae0d442b286d301d2288c358804b0a060bc472483190bd203d471f84b50b161a3c51040e781c6056c05180a701fe057c0ac80f912e2275450f843504661bd444d815d1392020c2b5835706a2159407386d31446140c17880e900961abc18c8e490bd238fc07a84ab096612d450d8a1514421a3c2d686570b0103d60ac815d02b627242b5814f0f561d8c91d82a505621b845088a210c862d52074c56506a21b4c21840e781c6056c05180a701fe057c0ac80f912e2275450f843504661bd40ae89c90106053c30780e71446140c17886c710be1fc425784ab096a286450d8a210c5a041c507804b055210aa073c15b0146029c07f815901f2226c1a885650da217f407386310b01039e05180a701fe03e40ad81591136057431080cc81c7028c05380ff02b6056407c889b02ba15741a88565069214942938a1b00961bac374865f0cc6160435886d30c5e18c406640a7814605640ad80a7142603dc1f58c6e814f038c2b283510fd6057c0ad80a301e625cc4ea8a49086a08cc0ac80e300961bbc05385290b6a020c0a7813b0d5e140c72485e91c7e039c36582b1096a1d8c3f886c110921a0a073c15f02b625cc671801d003629042dc8a2681cb0d442b2892481c7056c05180f30ade0d6c07185f71491038e05180f302b603a451980a702be25cc29485b50aba0d442b283490dd61ba407286430c061b2c25a80e70a062934369860f01c62b6c3318665107e291451c875d01b22b7a074c0a7014614a407985b50aba056c1a8856506b60d2437586e90c86180c07286cb096a039c2818a4d0da6183c0718adb0cc62cd4332883f148a018451c875d01b20512073c0a30b6a12d4158815f02b603cc4b984350dea14a40a783510aca1fc4424867f0c1e1b4c35840e58aba0d24375815f02b603cc4b9843504661bd429485b506ae053c1a8856506b6196c0838a39148a034c1528d75095617a460d86850da635e45e3813a81c7056c45083510aca140c27f8a4d1486188436940a782be056c05180f312e622842da8159067a0c9409a813106420c740258a331472275432d8a490d9610d4073801b03be289a051c0e90ade0d6c07a815d01d227cc0518bf5096a0ac4091891702b6291c0af89ab02b22a4c1ab814f06a215941ad8233086a029c2d086d10da617f407280e305ea0be408d8b97165a14c4318801b15d205cc400921903cd039648b815d13e6057c4d581591526056c192813502620c8418e804b01ce2d5c5d4865500362b7457440e381c610d411987630682047439c922b103204bc07240e38466038a053c233096a0ac417e80a701c704e40998480814f0bf42878435046612d4158876302621c5a051c12301d205744f9815b148e057c4d581591526020c2b58357029e0d442b2852b014e0ab415282a915d22ea45cb80e30cb62fcc02584350a6605f4369868f083e16843218bd30a1e12cc051417d82ba27cc0ad8a4702b22a4c0a7860f0c5a))) (q (ReplayFast.packedGroup 6 0x186415881cf058e1a0435088490db21fc2287cfb10b663f12282cb731f010d86063850f0a0a15dc0bc83d907aa0f4c26c84e1081e0d846a6875a86c314140bc83d907a6103c1ea84e109b213241b081610aee16242a88d471f8a1a1c0e78fc28aa305842bb85511aaa1d6a294c5770a5213ac8fb8a09248514160b0857302f21eec1ec837107aa0f4c27084250ade10f42828fa10f030e9473e450582c215cc3dd83710a0a3e7c1d28e7a8a0b05e41ec83d5099205842b987bb06e20d842bb875f074a3a040e785048ebf15447d2450587aa13241b0857705620b1c3fd800d1f96016c10185048eb7027c24786988d0f12642bb857507aa0f4c1b084d909c2103c04f86870cd61d5e47786708a1f031c2878f768eab0f541b084c91f0e15463fd82c70561143e0b18f81180e475464191ed0ffe3e0c2bb82b104ae0b1c141913305c63e1c35b818f0bb21a82063c5510a1e16ac35481630aee031c60391d51cea095c0de8bc88e97031c7d5471b818e21142438f988a1f154438d850f02c6301c8ea87498aee095c1418e77037a065a287c1630a1d1c6e2a881631efa1c5e2b987bb233a13241ea83d906e51be60b18f51090e21122a8cf771f263e3437c8f8b02c23e442a88b730f7a1b1c4278f648df3189c7c646e18a2214641ea435d83de0d7410f823b11ee171236ec23b043d1b2e1ef83c48d931b1c3f0882a8d8f00c400146bf9f161abe2d98f908d533e9c2d98fb28d3b3d5c2d98f5a8d373e642d98f9e8d3311c422f469789920f52341c0e10e8919ee25284bd0e89198e1f783d28c4b11942bb86251f6d197e0b083df0b4215cc8ed871107860e0232cc38107cf0ffc1f34625801a189422f465798be0dc232ac2e3056118be0de8aef032a18b60fa81908c4f05842874625819e118425e8535094903ee275836101f647da27fd1db0f7613fa311c511013d031e0b08179018e4672310d1bd08a118567d685b31f81178626891868b9f0f0422945b985c209622dac16f0c2a16a22d9c3df02f116b60b0917b180e05e4401876d0c3e17340b845ab9eee3dec0b18f8107be15cc3dd83728b4315cc8b187bb22f646641e2893d06dd154e1d18b7a8aa33e2c7cb8f91099e153e1ef895a8a97133c8ce45499f4a3e7c35b861f106220b441987bb0ffe47b43b68373031e172c0b84531874a06f403d43f187e2027a295c23900ad14a6275836107e22d7a293c0c924160342292c7e115a5143e8ce81790a1313241ec83d48a0b0ac412b82d905a20a4c0284503890e11443ec87d7228a455427fc373017a0e0227ec7dd08a513ee0aa875e89c7182c59f41a382be068a253c02f094d0c4e0ab87e8823f0c4c08f44cb8b0e15421a5c00d069510be0b0871085fb0bf421744b5962a132a259c74b241d12be10a867c8237162c08d44ad80264a8a0f1c60d08c507860f1835503c112ae006885c8903161443e44318b0a1be2215c60109c51086306920c82270cb4089441f86622c921fcc4c116410f8e2ca887086730ce43ab43db86722b5a1dfc59516450cf625d84ac867711241ed4319865a250a167c60d04b50ac630682588553148c421428f87b20f4a0efc4691766121454e41cf8dae096412b82c70506070456a81cd899211fc231417d87560dc20a7c1b3036a07440e789a2816310f405841438a361b4209dc3630b2a160209cc2d10dbd04d627e855509f504ce246837e82471454367412182aa0aa492c411f85d60a84389411d9f3a10147d441138d5203fe29c86e881ef17a46ba40f595ca039e3f7861e814f181424c84628147181c14c825a8107180413d8258807315ac2b789ef076e00e2036c4350149012e13480f5014e05640ad8113009636740518d9101ca020c0af80f71b0a1fe4676802b01fe04746d486b10d6a17544068811226e458c1e583c900da25dc4d48505062e039a036c3ff02b201ac0368d190eea16aa08ec15902b6044c02580a301ca36741f58db70d2a03d40ac815b0226012c05180e50aba0d24374812081ff012c0ac815b0226028c0af80f501ca020c2ae83510aca047407f8977135226d428282ef023e0c5c294875512ea1e7406980d5059e267c4d986950d3a1a6c1f186d1138d047607a815902b6044c02580a301ca020c0ae89f113f6273c18b8505023a039e17780e6823b0d442b2815d0d2a1a6c36889fc81ff006c66040f781ea029c0ac815b0226012c6ce80a301ca020c654815f029e0d442b2815d01ee1b4c6d086b11b521adc2ea8bdd14b226dc4fe881110260c5c17787bb0eda0dbc0b684b3067503de025815902b6044c05380f70d6236a407a8d9d0146364407280ff023a1754090c9a50d2e1a645ec411d814e03dc358855d06921ba208dc5830d0a16ea07fc81110261eec3b68b7306de05c4232825d0c7e33042c183ab1b3103de0ac815b0226012c6ce80a31b2203940ae86b50baa204440987bb0eda2dcc588817081eb028c4c940e98f4e0f2a073c2cf02861e82071c2691331029e0ac815b0226012c0518d9101ca0fac2ae835702be0d442b7856506b60d242fb80a71b4a1bac49286d11b521b5c0718da10bfe2f7c2678a6517f2311464b8c9d137e0bbc1fc850f0066457c017812081c705640ad81130096369436b80a301ca020c6ce8ca907d615ac1ab815f0c1e1adc4cc868f14d6328c64e89c717fe) (q (ReplayFast.packedGroup 6 0x3e1c35b861f106220b43dd87ff23da0dc4143839f031e075c15f85e70b8906e60dc8d3b055f09b4143c5770cf607c412d81f3052a01220dcc1b9039e05843d584691eba121c3d38e7c837306e427f81b904ba0a1c3f4874b1f5a3f047ae862516e50a1e7be83e91ef507e614c81ae837306e47da8fa11eba29b43eb91550f020dc20dcc25d03723de42d68f9e837309740dc85ad1f66140c7ad41f7860e0bfc0f841b99efa3d4473780e394da0e94553408b818e0a1c1b0846501c606e47bc8fa11f323e7c0b0857708c213241ef81f71852022c7b341f782c209747d286b7039607d40f882c70ff506e6071857708ca117c23f81f702c606e45768fac837307dc07182af0372058c12e8ae522f205c40fa81bb85c607c20dcc46d08d6058c2bb846508c2132422f847f04ba2b948bd8c070ae645e442b91d523b605c40b7837f03ea06e40dd83a1070207c40f782c7041a44cc0fc91351f610b2635b86a2855f15dc232845f08fe3dec0b18aec83ef038c2328f771f1605842bb845f08fe2bb20e5c1710baa1ffc3b340e38aee119422f8461099211fc12e84eb01c6072c7d08fa502c23e7c35b8ae522f645e442b81710e661a8a0e5c57708ca117c23f8461099213ac07181610aee1194230845f0a6a11fc12e858903963e4c6a68ae5180e15cc8bc91d523b605c41c081f507fe0f4c0f783f1041a3d742488ae71f8d072e232846b08da09742bb845f08c2132429a84ed09d616640e5816108fe2b948bd8c070ae645e442b91d523b605c40b7838106fe07d411481bb073e0e841ff83d303e207bc163820d226607dc0fcc6a50d461adc377852f063e1ae46a2876283ef07c417f8d5507e209b425d835c8397058423f8d251a523e447b28f970d6e2b948bd857322f21fbc42b91db02e205bc30d86a306fe07e40fb82af05920e940e540e39eee3e0c7bc8f871f02058c35b917b0ae6215c8ed86a306fe0b1c1b480e286c3031c14383611ef23e8426684ff8d363de2266cd2d04ba122e07d854886c3031c1b085ab04ba185435f85310b5a39ea1b0c361050d120e136805086c3031c12e80f502c20d041b08d4d1f8203ec7e4817915ca45ec8bc880b10ae05c42e585cd031d0d86063825d0b1216642d68d491a8a3d6c0b0817915ca15cc8bc91550fde13fc0b783710c3a187c2468483091606ec1d086810a161f1a1a0cf930b5a3e4207acf811eee058c68f8f8301f63e1c35b80f4850f031c35487ab039e058412e8361050e0d047d38ae5180e45e40b881f503e21b1c1708f6a868305842348fad07be197c22685a0850f073c37c8f8d1f6a11b42358d3d1a7234ec1b0816104ba15dc572917b180e45e4405885723aa05c40b781f503f207dc0dd81f10eb207bc3f18f59058e3dac1068fb922661adc143818f0d460d042f584cd0fe11be60e784691a9a058412e85770fc63f24572917b22f246640b881f51eba1d6424389851ee11aa606386f90b561aa430a825d0e9716b43a546f9818e097437c86270fd33ecc2d68fb48df33df47bc86f91eed1f8e13682e323e607c412d8755865e012203dc3a500f5036e6798372818f031c3aa80da8fbb04a402f47558d8a15dc12b875504b11eb61ef85e08f573e842348f9a8f4f478c50047a187e60d4a3cec05f0886015a1f8c3ef07e11d6e2bb8575091e2b2422f40db81b61d6c063475f891a3e1233dc2d90cf51d6e006871b0aee0ac412b875585220a5433d454da3ee28242a64749866a053238dc15d02b6032236ccb190b891a7624783b3077d1a1e7e08b731f5919ee168867b042a014233dc2d103de080c02840db818e036c287c0170af22eea06dc0c701b619ec3548f9b1eb205842b987bb09fe0dc424683a50a1d19ee06380db0c4e1a740b0871a8a1318441b844538a12114a331d15502f918963dc919914d9143e2bb85051cfd036e0c6857901b62e0c5dd45058532095a06dc0db1ef63df47bc83e99ea2121c22887d722aa141206dc18d01b62e0c56540db9efa3de42818f50818f031c06d850f07d1154611c821e8a530584258450f88ca15dc22f8b1308c214d400680d10252195427c43e981b611940e7816107d23eb45898f71096300c463743e982c211942348c0716263dac7d381610d8d073e7c184691ef9036e362846501b60fa40e785790aee003422f80d1001612542478129071e198c04f41cf82c2073c294816108ca15dc2588fc922f615cc41d91db08be3e8422586c508fe0e041ff91f707a6136427083ef013e3d74248862505121f7a258c4650aee117c0b084650d8a15cc8ed857708c21364270850f013e0fbc25883d28a1f124433d44b18a52058423f83ff0a7a10941c08a091f3e13243af43e981b605840e78c0707d210b673e825f82c2301c3b6825e87d34754234874886c33ecc2348fc0839f1b1423285771f2611a47c6800d08be1d14068846108fe12f409484e1013e0fbc1e983ff081e45247c440db8d8a11942bb8f771f06058c234917b1efa1cfc606800d16261d14068847f08c2038425e812909c2027c7a883ef01b61d5459840c7818e0d842d586bf0b1218542cc8161180e1db40e78e7b04bf06f4577862d1671073e0b085730f760dc48bd8803190647b432a850f039e1adc2588618839f05e40b085730f760dc4216917b100615dc2d985ad07d21adc69a8d3104be) (ReplayFast.packedGroup 6 0x19dc2e04611899e1842508c3ed1e5d11062208a1080df1d0c8ea806e94271704508c2450bed18463088b72941f12142284137890a04da492c58f124918de2fd86850c6d27f6303858b07251fa624384cf0fd127ce8ea861486bf10141af49f189a644124f1c4851309276627b83d48ca720f432940fd81fa1c424eac6d70d3d20fe244883e93a3058c0b0902a939b14fc371483f851220fa223c4470775272e0db8c2681fb12243a091a301f927262f385e28e1f1c3c8c849c784fe278a41fc4cf0fbe20fc22a49bf87c23cb24dbc031005a3e9a4dac12f0209189612e86250c7920c623488308a13134c28449b3805e27324d5c4d121c126a62348ad2934b31940b649a398b618f230ac1bf0c29267e29f86e881fb03f4584470b805a04bc4cf870a84d30b1c134816c8ea300b409787510e151f2e3e5866a8c6b097431a462195ce1224310406f96122b9c0378002933f1cfc06f4997a2f620ec3ef46638cc62b924c4c02f00563bc24c3c5fb0d0a18f24bdc20722e925e626a83ca92ef0ec42fb497585ba07aa4b9c2d7041207aa4b4c12f12871b5c465493d95f20142492cba303a60624517818692472be40244917865a1baa477c3f5043612ca461c40924f1229e0b1804e88b71b8422d48a183ea07aa20dc161037e106a44dc163237121f6108925690e30eac58f486d873e11941b848699f76160c7e0486787be214a430c4990739217e88585832219106e3878c9a8827106c209809e8937126c20d839c90bb058402748538f76458c429836e8b9f1eec8d185cf06e50e861d0837290970584637484980523bca423c3ed004e46e2421c16302c2420a298d15506de202c8bc85308ea31d44082483fa34620f241cc417133a2432419c7e10f7a20c65c38370905f1224422482d8f76468c229c45306e520ae8fb849307a503f607e8454902b19dc36a866a8f9719c4199880889270f3c2ad87cb07c50ece1d984930735204e0fd895e901f00c4268916085cb0f7c172480d8062101c55b89688fe70ae434947f1865605221e1c48718de15cc8ed91a3099a0f0c22a47eb8aee2d7a3f4c40523851f8e20380c08f8f3f942c290168f731ee42c2858720311ee67f185831fcd1ece3dc85850f651ee68198583206d1ece2c390708f530e8c05947a78f521e9a3d5d0eb0b0643ba3d4c5850b0e44aa3d3d0bd0b0642d2397c72f22491e7680b8583203d1e0657180b28ee3446c2c1912085cb00c4268883908d20b923b3d1db01651d962438fe68ec741842c1905c8e9715140a44733a0de160c83b472f8b06449a38bc0271ec51be60df8b2b1b1d1b662348a6c8d930fb48dd46bf8052000a35cc5871e3d1aa601487108d371034343c21101811a06941895c8cbf31940b745a1874a168231ac6b5039502861ec80a106f918b61be80bd12b9189633b85a88c3f06fc3b587730c2b05b43168d8e8bd706d415a81b087cf121c8ed91a307ce13322e9c60f0b11172e0c880788b6b121c8e080b28b570fd42ba821b0e1a12b43b884328b43317c420456d836206d415a81e68a9307142da450988d21422298c5d30b3e05b2297c4870d9114ae1d2850f88d20d02285c3a506f913f6268803109f9140e1d2865689ff0a6438644e3853219c2266c4870701122e1068bfa88df46dc0be43e9866a05221d7d1f707a613241ec87b287432e6c3db434186e24a64059420f874645e48aa87ed02da25742e585a68167121c1bf408b8116143c05941cf8a6e315a07ac47f07c5031e1cf83ff0ab502ce04580c7039e02cc2bb846508c203d422f82af092a00341a580cb16ba04941f484f88373049406540f58aee117c247849508c2136415780f502b618d207ac3f1013e103c1e940b384ba03d42d586bf037216b473d81bd02de1d9489b819701660a247ad40b3839e15dc12e80f50b560d04107849908be162400680c50166080c29581ee816709740c781f5100205c43b584ff0f7619dc1b980b323e9083e7d78e7f1f860f7c0de820e868303d42d5816104ba3e4c7c88f8b16e61ef43dc876d100605c430f81f50d6e3e5c06186c71ec903d60e7825d01ea0d0412e81610b122b948bc9155099a05c40b783710cee07d40db839f0b8a07bc11d848a839f09741d781cf07420584572917902de06f427143af88de09740dc85ab02c21afc2d68e7b037a0eba237c46f09c60e8412f850289c739dc2348e7c899b45e43f7816f0c3a06f473e446f8a06162412e84cd068a0d5415d82bf09161ef43b6817103ea11ba266c00d050e140c2bb846b09c61f8c02882030eb213341ec817889c7159427145039eee3df40e781630e2d13fe3b587690f76200c30e868681671ea405983b10b89138e2b5847d0ad9133655583d289170dcc1b883d9073e1b641e9446d88820fca235c57705b2096c19781f287d315dc1718bed09c6199c12d43a19f2611a47c6418f90da015a045c0c7031e022a1b4c2bf0d250abe15e8824831f063c232800d0ada0aba1b0c15b02be015a081c119020506e630a8f82831f063c0dc8579001a002c1a5836104da19ec39782ce86c315bc0ad87a086bb0bfc167428786120c1c3ce8286831f06e412e818f06ba3e84696848a86bb063c0b0836106ba39f21b0c18f02c209742d68e7b06bb0e945bd4287869e0c2418380b300ad063e2c481b904ba3e0c68f8f8101f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b404c830887b7181c30586e4861324541f5816104b6094c303860b0dca2554136805106120c2c452894b01e240ea117c22d01320fac3bb825304da09cc028412d845a02641f5812d118208bc1ed8051098e0b843bf44c7921605840b1825b04a6181c30582bf211e0ce44a8864712a90f6e168822f03e20b4448a834d121605840b18db11b5a08b404e80b707d6012491b8902845f08b404c83eb02c2058c3a381e3128e421c117805105a208ae932822a845f05840b182931fb61224847422b822a051a096c16102c604b440e822a845b02dc0b08163066a086440e8a8d118108ae54389d0813b02dc04c816102c608b44438233129e131c04e8335043223047bb806b163224ea04ec22d110e08bc46980b70456238c0f484c707b602641f5816102c60a14028820904a6066c7bb809d1e290f6e15d83da898f02dc1168887045e234c04c84c7068a4972263c22d110e08ac471822f11a605cc10280b703d22454119894f01320fac0b1805114c226e419a833704aa23046298b1912aa182c2b0893b0da201ac4a58f96845b0264263894f045a08c447188d30a7e081c057453f816e07a41f5853f0336086414282528a7f02dc0f4809903ba20041edc2b504a50a960698fda816f23cc05b8227044a055e4a784c7110d02de47985db01320fac0b0816307b6221c3c188c100d2084c3c487790f3202dc16882d900a20a7c0a0890b056a0adc46988930036071a0a0c29f02c60a2c14680d901a6190c4a38893058a25443238955023f14fc48b40b791e6058c2ed83db110e1e0c460806904261e1c3cf857d02ae02648f983eb122a0bbc452811f0552254c37882f1084e0a7c05b8050823f0c340f540b791e6176c3c188c102c60f6c443806904261e1c3cf891505de22943c5857d02ae47cc0a0890b122a0aa44a986f105e2047c2138903054a02dc4494141922a23cc1ed88870f062304034881d23e6058c199829512aa3d947cb80f10282252a3c1c77703e51dfe1a281468eef0b8490245db86460c541908955122a230417089d2898f026426343db813247cc47983db129e131e22485f687b717642ed8955127624fc404434f85c20452177c0f105de0b2a0a0c2a91149026604c8887048e253c0a088f3068e17642ed8955127647cc4044099828223cc1a7822102c60264469823d048a238c535894f15022304034832104261e3439c8819006600ec01f88a5125614840954099868e02640a683db14e6255204cc355028a05044798161118201a404c8e6e828b006c2638892813305044798163044223040348321042615f40ab820111c612bc6948f530132242c06982a311261e54213409991c605044798163044223040348321042615f40db8157013234a40a2824b12060bcc176c2a7084d0516471814111e62304190881d122a0bb40a24141868e08d4536814112aa06ec374475da11e1b5c8484145910e234c0ab816102c605144818277151905061a38a6d046a08e4443823711a608ec4a786f50eb2052c460832511c605043ae889301a60c4c48582f305da2a0c481475d846a08e4443823711a608ec4a786f502ae238c1aa82210f2a051448184c70a660a8c485824b03e114ce0b081630f09131e00f84c7124105161108161054e48ba0a0c533064a221c0ab88e3044205840b182ad11261e540a08903054e109c389875d0e3a1e0c0a281c7013607f20a0c8e30442221c19282ad11261e543bb8533064a055c0b0803b03fa1dfc922875d24b2050415180f112162a0e12589148f2b0bcc17c89030eef02dc45242ad82c2058c00d82ad0626071c17982ed0eee240c48a879504960a2c4854a6d950620742a28a6c950708e44438237046a08545418a81118200345498a9584ee060a549c16102c62a364e88f77150f04bc7ed4a838aaa238c1a7816102c604ac452803b1e2a09dc43f4a81868e051a536d1f714da24ea539c54512761774479823b0bae253a536c3eb0df626ec0b08163042a42142048f7694d70b840f54a65800a180413c82570997132c12c4a638bfe1182530c32f0476014252fc2bf0d21020602c843d01020d4a2a9c1610aa529661ea846108c6146452ac4b70a99293e28884b70a6a027a526c02b07c20f2a525c3b1174a16ea524c4d30ea1291e10689ba8e1f058c013870e948b09ec589482d83ea1d62229c46908a51d862c88760902711a4416418f824a063a27dc161102506ae18e84fa834706ac0d1469b82c61a6a189c22f062501c62cc807085fb1bc417e4a238b0a288a4e4c583139118de2c1863684ff004413f459b86ce166a24dc01509350ece2c683b2948718142824a41841a01e251ec36522b928e652b8f38946f0d940054a3586c64572519cb4f23ae05f227fc59309fd28c60df89a4888b11145e845ab802616aa517c0bd06dd24962c2892491df005c47742df8026163c16f4a2b80262eea39dc73b0fb211524c8c5831321289e903855f025526461b189909447001c004892488a71f843de845294430d8c3614a1f86ca46021d3c417074d279e00a8bba9073005441c49cb802e45f24e4c5fb13cd18b64e4862c8dab476c050462da28a44dc1be89cb03290fd636a866e85bf0fd410d8433095a07bc16f81d70df914061d1861f0a02476c31645cf8ae6173c6374a1d8b2e160250dc4650c7d28660b18c6e942b) (ReplayFast.packedGroup 6 0x892118c8cb112e03544a6422584360fac11882a7054a03fc145860704b60acc11242a5843a0fac30581bb145a096a07fc21d01fe0a92153c3eb10de09ac36f42a59196086c1f5816102c607dc36f82b3057a244415288968463087412c83db0c02493c2838253043605840b18805053a0d3414f82b9056e048c15388cb12ca247448388d712c6225c0a883170de20bc41158613062608c484690f7111e24644f6833a854f09642bb924f0a0e168c145c16102c61d72116c1f300da0fac29d8335045a0a2c37d814885170234043821b066a14ec1f5816102c60a2c36f86610af6181c305860d07b63f6c8479091210e122436b894d0547128c25084b907310a2e145828d83ee094a145c34d04360cd414e826183ee493a117c4f70a260f4a116c1f3066a1ca4036415584da094a0a0c21f046a07c2096c6d711f61b6c465409d821e0266198825a80db04b40f9809900da04b4437809d07d6086c10e86df04d60ae415a895103e205040c4857704b10506481891502c605fc283860107b61b344aa89531296184c87b412d80da027404c83eb05a20b640aa812d0282071e257805082ab0b6416883eb05261b7c33e8050828b023c3a580928283027416c829d025b0b8c0a088f3028a0c8c190812c828b027415a88d3028223cc11182b71126055415c89510de60a7c125890305c602640308163042608ac2be8953084e0aa417a88a48283027415a824b00da02960f4887e80db027404c83eb02c2058c0a0806d05b20b8c0528139051a0a4c84740a5813a01b4125890305b20b4404c806107d608b4149805103de08841f5816102c61bf411f824111a6221c4a782a7028a10d40e380a50e721df2116c06d05c60b640a0816102c60a34847406d828202740b0816300da0cbc199829723e608b2036c141045e0964036809d07d60acc02481f080db245404c816102c605046d88dad013a01841f588f323e607ac18a828d211e0a4c13088d30446084c3c6857d0e720a2c481830700a208fc1208887129e0514036428b85d60bb2130c14103d608bc1f5828504b1050604c821b03e6027414a829107d60b4402882e1013213fc10d91f30dca255447985dd0bb224ec4a782470e9619ca04ec09907d60584485809d028209848f982a1051613fc907813103e607bc16c86fd09461b94160894712aa224c32580d71fd10a2e13091f3013a05840b1828b0c0e07cc84782d905190a2e04e814104c247cc12a82d9051a0a2a150c60d04ad0a36321816302c2424437287a28517050404e816102c6423c133c60704ad09860a0809d0132086c10e8257045f05840b186070c160f6c116d08f0f4642420a0c26d028202641f5822583ee1b7a0e4c2d903e5050604e809902820aec1f581f305b21c020a0c90b11e60c6c030816102c6234c11182a304261e243bc879903920a34098826d04f6190c2cc816102c61a34846867912a104c600981ac813b09dc04e412d845a230204ec90b013201841f5822f04a60b64096809d112605043c4813111e61b7c0f482c1024104c61f58163042604c4110805082830274449890b04a604b417189030542058c3cc828d0c860894162814112a22304323822d86722552112c90b04a6240c150879105b208bc1f5816100a20804112409d9216094c09682d912060a84117809900c20fac0b18155013a1b7c02888f30442080410988e3024215f41798245084e1bd44a7409d9216094c0968903054202640308161013a1e6c3cb878b246a04c447981e9044b0984471413186aa058c1098223044e0894469894f110e076c224925a825b0b8c16c831f063a255446085470dd1027616c82e102c6050414588c101ae05242a08946813304b404e809904e208ba04cc12d04ee026205bc60704b5026604e825301320fac16c8051025a027405b81e904d602bc8cb4121830a02be2bb8256813b04b405b809907d6058c197826300a20a4413582b9056e0ad448189511126234c04e891505c607a40c281830b0e003c36680af12a6221c309801b1d79027604c80b7065e0fac096826300a20ae44a886f30262230413582b71126240c04e82eb062e0484116879f0595098e168886e845f0b44129422d9182054405b832f025a027404c83eb00a20a7c13582b9056a240c4a8822b12a608b417181e9030a161c366422d9182207448a89ed01e222940abc523025504c619783eb0df6051a096c16102c604b47bb8131045e1d1c14c81e3128e3d447c284891ef904c60b0812d1ea204b40b0881d1ec6230469081631eee3474116809d016e02641f5813102ae014414f82911216034c44982c5057a0b044a8890311a6098c17582f3122a07a4471426382c2058c389925906da1c7491a87990392098c33c828c8457058417b861304cd055e0968161103a3d8c46082d1122a03c4452830d165104b6116809907d604b40ab829100a207dc04c822d07d604b40ab829100a20b4405b819b11a60a6404e8903054e08ac168891505d2058440e88c102a20c5c15692590f3e0bbc16688a50d2a0c44372894b12a90ab66c3812f1abd055e116809d016e02641f58161121608bc460831d06120b440f4805111c60a7c0a0879b0f2e1c7491a815712060986179826082af0a7c18e816102c60af415f82bb1126254446980d30de60724156859d02ad0c2611788c1103a)) (q (ReplayFast.packedGroup 6 0x58c7bb89d1025e424400081050ea621641ff8b030d4a1d343968077041a07bc2ec8bd1110503fe0b1816101e20b8c05f9091058e08b410680ff07fe04d4847828b18761a9442b881a826b03fc1ff80f1017e0b8c170806d02c2058c0e38135210e105c42185b11fb5071e07882d107d608b436f829301fe01b408980ef05fa0a8426c8411057e027c248866e81ff01b4078822d05a20fac36f82e101de0b8c11780ff05260bb207fc16102c602fc116806d01e2044c16883eb0dbe071c1719091058e423c14588cb01fe1a94150885105060adc41a8fdb112e03543ef42fd82c2058c05f822d00da03c408981e9038e0b8c84882e113a203bc62b84f9210a15a428b85150a2611fc24e908309320a2c07f8933115e25944a288eb120e1734020861705f908be1178134845b071c0b1816101e20b8c05f909105c2274407782c700da00041168c57026a42142b4847f093a420c00a8499012e0a2c1ff86a50fa60f32116c16102c602fc03680f102263f6c0e382e3212203bc16383eb045a105c1ff8411108616c4843860d09b2027c753850b0f8647b4352828b09221a62183c0451629071e078810d00d9048616c83eb057604e438040bf81e201b4086812101e20b6416883eb017e086c33981c70522068c02882430959071e09080bf0ce61dd421e8013043603bc907841d03de2b2c58a412181e2044c03640bf81de03c417182d905a20b84163806d07d60584090820d03d208540288291038e02fc00b81b315f2075c1508a7b026a13dc41584930a2a0ffc2e390351f022c0c7f241c781e20b6416883eb02420854028829101de0b8c170806d038e13dc176c26d0541071e148855f0ac21444289842507a604d4306845f0542129415f912e82430fac2598121038e03bc07882d905a20fac24f84a50c1a0a6452185930cda06bc15f828511ed04860778567084a04840f741c781de03c417182e1058e0fac0b082f1038e0ffc114843b087a10e41df8231025a3e147f49039160604bc46582418bb22312118c94d11e217644a4412d82c208c47a8812d1fd508c60b0848d205a427c4b48f78845312cc21241c785e205841f1822881df03c417182d905a20b8403683eb02c2155429b85390a7614d407784e1060e090415081c70eea2b14178829100a20854114c229125a1f9c43c8f790ebe3d420e3c1c701e201b429b85390a7603bc18382d905c20b1c1f589d103de08c409c82ec846303c403685370a7214ec29a80ef060e090415082e302c2058c14982b71fb60a2c11841c781e201b429b8539038d0906078806d0a6e14e416c82d1061207a41f5892d0482120a184c26d01e201b429b85390a7603bc18382d905a20b8416383eb00a207bc09c821505da2742183c27705b20b441f582a1038e21fc15a8051046e091449641c78ab207a4090cbd1125903be03685390a6e156407882e305c204d41e980ef02420d5413581c703b60c1c0f4925b12590c1e077812100da14dc07882e305c204d41e9826b049e095c07783eb01e20b8c170806d026a0d942bb88e522f9048607882e305c201b409a853707a603bc12782d905a20fac028820111ee09dc090424f85b20b441f5824b038e0ad437e88f6838f15642aa8aad07fa003c0c1414f85b20b441f584af00a20a4416c82d107d612bc028826b029e05462bd8256829f0b6416883eb029e00140a88577049e23940c481e903a21c020a8c3eb05a20b6412b826b038d03be03685350a7203bc0a882f18c0e0a642c9867482a301b429d80ef0a6e14e41f580f105c60b8409a882b0eea05840a88f7d206242c485989691fc10546036853b0a6e1dd40b081511f0a3fa426b909c82a301b429a85370a7205840a889f9045324dc4a685dd11e1054603685350a7614e407882d905a20fac0b081e9042a014414f829113f2115445f894d11c224243ec81510dde0c943239145104e0afc16182c51202234444882f3045214cc069802106fe3f72077c0f105c60b8403681350a7614e429b82c707d605840b19091210e0bc41168139060e03bc84743078a6a14e430382930cde0bde15f825681df05840b180ef1fb508b61e98095045a24b2178c0f105c22744036853707a614ec29c855905b20b1c0b081631eee0bb443c81ef009a208a176c16102c63ddc106821f04760ba47ed42a591960a9445e42e9825e2c0c46582a58bae2312116c1ef009a0cea112c1f7056105061678b3b056103c6078806d03e608b411282a505da05040b081631fb61a541a1832f066e0b3c12d90870c02181c091908f05160ba42448911129a034c29a84a1097a225a176c1f3054a05840b180f105da4242177c04903750bb60f9860b05da0cbc12d42ed83e60894078814082ab05844b2890f112a258406982ec81e307cc10c821507d603c4028829102a90bb63238fe881e30a340fb80f085d7058416582ad12c90ba63bd88b881e307cc10c806d053221540788afb024f0c3c59440f1856207cc10c806d05322154141822d044a0a940b082590c02049c0788f87207642cc8638feb025e122439d80de81e303c4166c16105960b3435b8f831fce25a486142cd82c23f9485f8b3112850b2e81a86b7206d03c60b081f1061a0c3c45688c912ca246c07882ad8dae40e2153c26b0522094a152c27704a609642bb88050b45089603681f3045a) (q (ReplayFast.packedGroup 6 0x13241f5881d014a03bc03f8331137601243ac40ef84da0296170805f0992045440e807507d605840b182b104a60cc44dd81f1046a0c3402882912122421c267908523ee151462c407587d61bec03a826b01e2029415a887e814b01d407780a504d6017c26483eb02c60a8405883d514120ff4057889c81e301d41a680ef014a081c095826b00be13240b180f107aa02c415082b700220322078c207155a10dc1fb40ef829e0a9a05fd0db07da3ca2052c07504d6017c26480ef07aa1b84290918480eb0fac03a80bf014a0b4416c8051095e1b4402f84c902c6147c28d83d501fd029603a80a501e103fe03b80b081e321bc36640bf87d61bea03ac3eb0df601d203fc05f0992207417083eb04a626ec0f88335009101d603a83eb03e207cc437820100fe014203ac0bf00ea09dc16c83eb05a2014410080f10aee23dc0c240f185b20fac1688051095e017c264816304ae03c4058824f07a903c62318497053902fe1f580a505a20b6408240a583e609e43008259014a0fac16881e900a208dc07f40ad84f2018a052c2d9065e10aa03ac3eb00ea0804102805105b2072403fc32f04ee094a03ac26300ea0fac257805105b21c2203ac05f09920fac0b18075014a02c4306846300ee03bc25b809f00fe110c05687f907ed02b61f5812b045a09dc21082a105b205d411b870080ff0294077816300be02c403f812b001e09dc210805b054202b40ba407f80be058c03f80bf21e6438479985c707ca11240e340ef80be13240b180b10c1a2d0a05fc16301de135482280bf1e1503be0b190db1e5202fe35b8212816302c4874904109aa435a058c0b109a6133c81f40b19356412a052c05f09920fac0b183d5141207c447b81ef05b2014411c823b045a0ff429086e100ee029405890f31e6621dc44084690dee172446f40b182c6134c82288851e1502960b190e321d2221479540778c1a118203ac05f09920fac0b190f7208e134c26a90e521ba01b63068a5880d71b8452a405f87d6058c03680f105c20b4416c82e301de01dc03580a500be2c9c0588075017e01441008123026a3cbc87783ed0b8e091c0e3413580ee03c416c82d107d602fc082c05104020412091c07701e20b6416883eb017e014410082e300da048c082c8f701fd02fe07882e305a201b447a807704d601b407882e105c603bc03580b100ea0b4402f8b27014a058c08280bf054207a415a80ff026a43ba05fc26b053e058c082860d017e0a8418c82b5057204340a98935142243ba0a9c931114623fc4768933119a24bc45d86f102a60c94111822a820b13dc2889184816301dc0a780f080eb03c417182d100da183c09182e100be2c9c077806b014a02c403a81050b8e0fb419d81c6842722b4498804111d1041603b80f105b20b441f5820100a202c403a806d05c20b8c077806b014a183c091805f164e084c082843d1629084e13583ed11fe184c4978011058a0322082c8ad126200f444640b180ee01b407882e105c601ac168860f0246017c59382d9058e0fac000816319ea33e47858f331e5a0b2435b8859109a22b43a9880b020a04d40fa81e90402174447c80510642089c14f826b120a0bd4389878b0426018403480b1111904d603680f105c20b8c077806b014a171c0f7843b18a5017e03680f105c20b8c077806b014a01dc1f58207001e017c28b84f70c1a09dc44e808583de060c12b858515b901d603b80f105a20b641f5807500a208040f780f105b20b441f5805105c201b40b180ef208a0b1c10686df0476052c7c8811305d23fd203ac07501e20b84168806d00662c9c03b82e301de09ac15c82c5054213dc28880cc80eb03c417082d102c601dc171904521e60b641f58075010a0804028813521d6076e0ed8ae0826b058c75d8679075643c428480bf21c5021603680f105c20b8c03b806b05a2183c091807500662c9c09a808503dd04d6440861304ee04d443d803b113d071e46d86451145029628983cf09f101d607882e105a201b40198b2700d601dc07782e311560fac13b91850022315c28880c9079e130c497809f007a10f4445406b80ee03bc07882e305b20b44170806d07d608bc035805104d60a8415a80a500e904d646c88e70c2623a203ac0f105b20b441f5806b00a201b417082e301de08bc03b826b05420adc0f78207164e0324008807680d7071c07882d905c203bc09a814b00ee12bc100806d00ea0c6417182d102c601aa116c00f1529071e33e8076826b01dc100821703dd01d603680f105c20b8c077822f00ee0b6416883eb017e01441008075027207ba03ac07701e20b6416883eb00da0b8417180ef045e02fc028820100e902fe1358293054101d60f7806d01e2044c16c82e101de052c171807705a2058c0f4814f043e01ae11b823b04720a9407f812300ea02fc1fd887700d63e5c7c986b712ca175c4ac40bf9f2204bc7fa407582c63d948228075017e0fea07fc2790b0e061205fc06b0bae222203bc0ef01e20b64170806d02c2058c05f89d101fe3ddc0a58077022601d47ed812f117a0a942ee86dd116501d64658941125201d42a888fa80ef02fc0b081631fb603c416382e105c603bc05f80ff07fe0b640a5816102c63ddc84889d1000204bc58181050ea6216435280770876090203bc0f1058e0b8417180ef017e03fc16c814b02c2) (ReplayFast.packedGroup 6 0x8a6000895e844f15742b7858d0849088e0008a488443000458f4213800246e2104cafd19a60e9470041fd800223520a8c1d104d605440fcc0af031107de29e84a0838f00442c281c683930ea42d4856306fd0266306832b0131071e28686fd031506a613b82a0834f0a641ae8a42834714e40f141998b2607e20c2c277030905de36686d309b6146c03b416b8d2212a4260845e82d306cc11b81b481e31b3447a80f10da1058e8f6883682c312f4261845e82ab181c89782f102a712ec1b44151800a05440d9414f8c0e14120a5c2430169051e0b981770c7d04d616a8506826304b482689f121f504b6095910909aa413a095c4d1099e4162093c6df04360a7409c82608203081c0f540ff8c0209e426540f98496066403b40f188e6298a06fc2b7104903260b08704814b0d8404f83f10fb9022615981bb0eaa47ca03fc29304da095a03ac0c9019e147409540698c02096202fc58d0b01013601689b480030fac000860b05c601a402691f30cc21b7a026c0690002017c26482e30c161acc1f5804d00ea095419981f114ea07ca03ac00123e60134000805f09920b8c30586b307d60cdc177406d85c63152026c04d00020d141aa8a84809b01a4000860b05c60fac0268219042a0144148825a80d30004305805f09920b8c09386b0809b47cc000c05f07d6058403a807f00da0134082800105420b3c16c806901e200040b0805f00ea01fc0268105059e0b6416882a100da0fac10a848280d301a4000816100be01d403f804d020a0b3c16c82d1099201dc1508633011201b41f5858f0b26165437283f902d2029410a8051057a09bc2fa8135054a0b340aa40a580ea01fc026816100be041430684c908c611fc034806d0b2a02940b48001059e0b642c986e5011224b43f38878814b05847b18f871ef612747bc40698002058402f807500fe013408282cf054203fc036400182c2017c03a807f009a041430684c908c601dc25b808900da0fac1488001043616ac00980970ce614f4052843d0346107404f84ad070611cc121833d0b7615b2000c16100fe013403a8001205e3d8c81d812d00be041430684c908c61004036829901120fac1568409119623ec4a080690a7a08a421e888e8003058402f807500fe0134082860d0992118c200806d0532022400084d51fbe3dec097813111950006096816100be01d403f804d020a18342648463080201b414c829505220a0c23f808907d600046e88dd5218e42ac7f58f87025e037c46588b30e7a1cfc3a083230e9e1f1441e88290ca2427c2ca8017036203e416382d104961bf40808051116a22c417c822104860aac92c8875248a00ec0fe40f980be13240b0807500fe0134082807701120ac445c80f9018a2262098c4d50dae42a2096c06d052a0a441f5821500a20b440b0805f00ea01fc0268225020b041481d9031099e40ba082d23909aa134c850408980fe01b404481050432051a082c07f011207240a3408980da01fc27f833901121514077870d0af610cc07f825681df0a540a440a5887623bc20e40898026086c49687e701250136036807f00be13248fb83d51412048c044821b083207bc02681490ce501360268b148113017c26491f700da048c04488090b2a164c2c7857b014a282403f8075084a155c2a2810501dd04864fc848721390416052806d00be13248fb80890b2a282421285450b1e17cc09188090b26078c03f807502c20a440d481a3046204b491f8fe881df095c52f814a811301b408280ef011104161b284330b5605aa077c06d0246017c264880923ed0226036812307d6017c26491f714120224098810500a20a4405282f100fe05240f18075084a005c57c81b304ae0b0c0eb89dd0c0204d42af86cf01de0baa082c3eb00da017c26491f71412022409880a505e20f5403a82d1051a0c0409081f103361094082857717a208241df85bd11b904c610a82288113017c26480a500da28241ea91f700fe01d41f585550aae15142a18419082a0224098867b07f904c617884c903c60a440a582bf058a095c3008131000a15fa0a5c4c903c6058409a814b01de40c47e682ad090e2532077c16101dd0226036812307d607cc0f88089034e094c13680488113017c26483d503e2155450483650112002a0a5d02d09a64252098c2c3036504165048365084a0efc26283f104160d34348838d0d1d029602f84c923ee14f403f806d024604142bd813104a21c340a582d10c0e1b9c30083eb07aa029403a81610942157c25d86cf026a0bac077c4d31fc242c40778f7c826b0584863903b1fd63e1c077c12f01dd04c6036812300be13248fb853d020a181c2bd83eb07aa02940358a0900fe07cc0f884330f4a10942508017097a248c066412385b2489a082c3eb00be13241ea80a523ee14f4036812302620afc1598105101244bc250413180da048c09083eb00be13241ea80a523ee14f40288215096607cc1258105093d048e09083eb00be13241ea80a504ae0a4414c84a300a20854259412185a207dc12c410589760fac02f84c907aa02948fb806d04ae096c0fb82d9101244bc25184b30b2a005c10a893c81ff086c090813081e306bc14281ee81df22dc46386471195029630680a480db01fc03a805f09920fac0b0816313a2424426a84d3210a01b484340a580ee0d6452a407f80be)))) (q (q (ReplayFast.packedGroup 6 0xfb46ba422d845a345436281b319d6009c109422d8d8a08b40af81590e3600140488cbd07fe08cc1f08d69133a140c6b2423386e61ed43db91450fa2142c6b2899d1ad200ac1e4422d836633aa02cc059009e0d82105c47f0ad106ce006871a8303028c2c68180835734540178d6880e701cc05181818ad615bc1dd4073a3e60b8c30580a306c6006c1a885650b1a0e2c1c686d30302005c03981b283030d6c1a4821e81ef03cc1048d89198236143b58aee8147006c2b5855d0ade03dc1df855b05c6012c21184eb0146128207bc01b06b60d24542401b80360d8c4ce80f70b1a15bc2b291ad07e616140c04195a26e093a0c0c15f02b60d441ad81bb131e082a083c3df055903de00d899d002a057c0ac86730ad615742b286ed05c610e4025859109ea12644ee40d38412187a05bc02b0411006e05b815f02b219cc1ab83510ade0d6c1a4819509fa034c6b0801b03ca306c1d481c324b603dc57a401b82be056433980d31ac2329c0bf84db09fa065405b806106ae0d442b7856506b60574282899b0d8627dc0ee8d790da60e946ba898d13be29bc56c8af70d82041c2fb801b15ea14b411981aa81a7065405b83a501a505fe1b280090839034e26d860309fa02dc0af81590ce60d5c1a8856506b614340f2849f01a60b8c0dd804b0806006c28e822d02fe260c36986ad0cca479c0c085068a3b05640ae89da8037057c0ae89af13ea006c578449f8c0615ac2ae83510aca127c1b384cb0cd2199c1718655235a1ab431886d28a1b13f428280d3020f0d5c26d855d0ad6127c1b3899b0d860d6c0af81590ce607742c5859b08fe13f40ca856f0aca17dc1bf85c50f92041c3f580350005141626d860309fa057c0ac867306ae0d442b7856506b60b8c025840313361b0c0ee86d30bee1ab432d85c489fb15ac2b783b689b7057c0ac867306ae0d2414e84d78c160b8c12d44cb85c60b3a0cac195016d100e1b28367086a135a0cacd6502be05643398dd90dda0b8c8f9804b041a00d426b84030ee6065457381c3037a3834700899b1b69100e21784ca816f057c0ac867302b6331426d810919820b8c8f9804b016e13242758ccb09fa331c0af81590ce6331410691330ee61014201441d8aba057c0ac856f083a024227ec15f02b20054048808f07fe083489991fd12ad136e26d84f185c6012a26dc4db09e210d226dcccf0aba159427a82e3197a2674663848702be05643398cc5099207cc1068715016f32f41418289016e337a26bc55d0aca0d941b384f4899719046da44c7805a134c25344bd88ca15a225dc3ff123d12e60ca84b7a26e0a7a116c4b7045a379225bc1bd03863702258c7d104c112a68a2824e894715ac2b783750945129e06c845489470edc4d343dd82be056c1ee8a51135a00ec597449382b2056c0884483880e0b52239c2c7059111be075816e80f711a403d40d980061f8206bccb5074a33ea069c15902ba034c4f489d701b227d2069c0d31756035454440d381ae034c54f44599a66332c1148cfc8893074c2c781ae887b26c421dc83b04d510e62ae85650692012c0a084f4886f0df400187c8886b15740ac815b0aca044408782e709e503ae104876a80030004075442b80024622213c001159d10060008aec87f7000465b43f78002173a037c00100dd0fc600086be87d700044cb40fd800203f21f2c0010d510f0e000854a871f00042584379800221c21b6c0010f590da6000866286bb00043644359800220ba19dc0012355015600080548673000438543338002211a198c00110190cae00083c2864b0004340432380024532190c0010fc50c7e0008c98863b000455b431b80021e0218cc00108dd0c5e00085e0862b000427e431380021b1a184c0010a5d0bf60008b9e85f300044cc42f5800236da177c00118dd0bb600084a685d700044d942e980024672033c00100cd0b560009166827f000409f42cd800221120d0c00103410b1600085c28587000461541c180020702156c00116e10a9e0008a90854b0004568429f80021c0a149c0010dfd0a2e000870684f30004603426b800245ea131c00115c90986000914284a300042b9424f8002477a001c0010005030600080c0848f00043fd424180021cda11dc00122bd08c6206838084130004388404f9326013c000803518dd03ce000875080a70e94110404f800205640ad81110ade159455681f507b2082402980f3009e330c65c8cc1005a11648a6404f80020f640ac815b02220d9400580f323ee0ffc02582c70462005c1c782e303c608ec1238241009e3452123cd850c523462120c0010482347c1bc8aee84830004343423b9a4e35846c48de1044637d2118c55d045715bc21240f3a3ee0ffc1b2804b0ad60d5c0af81590ade0d6c1a4899d0ce60edc0ee822b01e608ec11886c3053a09041d28db51aca38340de82891349090658b8b011aba0a246e6423b8b423762118c2310b4236d2118c001162e0e947028e0913320b8c708422b800215bc1ad85f70ad60edc66b822b0462046c66d899905c6338a118ccc7198a32f42b5855d06ae0d2414e84a50dd6337c144848d160a280c2ec8bc4841315bc2b28aad06a20d6c10540f386b60d5c0ee856f0ad60edc0ac815b041208c41168b5314de28a457980f31b0908c66e08b171bc908b60e281c31b5d08ae6698c61198d) (q (ReplayFast.packedGroup 6 0x133c074403d86e600ee8aa82628073164c8f340358952133200ec4051a45006e00e801b009e15ac2ae856f0aca0ff400680a4803f183423b827b0c7d00764c9801b80ba00742ae856f07a6006c0398424803b017400f801d006a33b46c8801b1a320164072802f000a00e40c082ac806b01740ac815b0069007602e815902b6007401ac1090869007600f805d003636441f08035003a018402e801b1a32000c3de83e1007a00ec06a82ed1b1a0dbc1cf80a2806b00d401584931b2100f6020803c8077056c0ae89cf02be05744f2803b12d5007e02e801b009600a403283e103760076149872702b605740fa804304261194066825d04420c8c0388229003a007c68f817313c101c635d8cc280cb0174025801b00660184699812f00820d5c22c404182be05640ad8041142e00ec4c0404182be05640ad8041007e25c2025c05d0036012c03081ab19ce03cc26484f080970174163804b006a000c3ea84c9035633f44ab801b0812339a02ec1e500ca03dc02e81ab00c2057c0ac8d1119fa13540798ce706261f5469183ff012200542028cfa80bb017403280f700c20f4c1ff83d5006a13240f2815f02b203cc673899d0ce633ec67b80d7166d017603280f701da01841ea84c907a60d8430681e502be056c02e87f900b203cc119800503ea00d4191829304ba45e412c816d03d206dc4bf8cb900e22bbc6a08d27044e06c207bc6ed00ca0d440f280610aba057c0ad834906c233b46d4844b00ba1fe402c83d503ea00e42648035133a1f04374822b01ed0d4603283510dda33b46c8805901ca0014660803906f20ab42c68d9886a305640ad8035022200d4025815f02b2056c6768d9100ba016401781e9000a023c68c406580ca1bb41a8802b005236421a8c55d0aca019437684f903ca057c0ac83510ce60d6c6c88da91b120f8411d84cf1b2a01dc232889a86b7019437681590aba159427c806102ba0d6c1ae83b9076e38d426883a086bb0194376855d0aca13e41ad8e230792385403b846506ba386a1e4c06102b2057426983a1894e2a9406a89fa86b70f841abc3ed1c350d462ae856509f201841a883e11b2234cc09783a104821834231804108fe0ce432082831b72095c12e832286a30d5c1a8835b06920f241ee8d911b522f7c1f9c4cf04750f761ee83a180c20fcc70a83a11c690fce03080f30446134471143dd9a660c5c69d43c98aba159427c83b980ee119410943b789aa08ea1d0c4d501e5019637680648367121c253406580ca0ee40d943618aba15944ec41b380ca06cc199c02905dd06ce6c483d507a600d41ff899d1b1a27bc59b406583ca15742b2834900ca34646d483d5099213dc30681b30dd208ac6c4870f00c20a0c1448da50b22216a115c361038236920d9c55d04560f4a032c061006601940f2855d0aca0f541e984c909ee0ffc07981b31a5a0fc414f82090f9244dc3b583850c82354468f83a11a4e290c5838332874318bc65c41b380c203cc6aa855d06921ba41d08d27036607bc10481f50ed6190468f8aef19710e861b081c11aa10e2e24484a6807b057c0ac815b14ee283401e897c866734b42b5856f076e32e41d283dc8467347c661899d094636d20f2c2c70c8228ec1a8835b1ac506ce1ad8349133a087a0bfc465074101860d58ceb046605640ad81ab19d6018401a80290e4901860308d1502fe08340f781f5035633ac1148cbc82ff018468a828b23f605fc6b481ab19d615bc2b283fd07a60ffc4d08cbc80c3057c0ac867302fe35a44ce8d6500c235840d98d7902be056465e81e507fe025410684b9036e260c4fb41e5874a2cda030c17f1ad20d940d98d7902be056400280611a2a006c339808f133a02446c08d61041a35941ff8ab509722cdc4108c3b0bc635f42cf83c880c332f40d58ceb013601841ab815f06a20d6c1a48333071635942ca858d1ac2306c0f2821f0422070c4c5438b835633ac04d838a866706ac675809b066635941c5c229053e07d439681ef041a103403c4333835633ac04d8005044208a414f839f03ea1cb41cc81ef07fe29020d5c00d00b3057c0ad805882ff0ef40bf8d1503560e2c6b283f31b020ccc24143f3877a06cc6bc855d0aca1bb4171804b09ea0f1613d8654871706cc6bc838b09920ccc0258d8105ce356426887351ad90e2e1b183bd02fe06ac68a8d75036635e41ab835106b60d241e587cf0f9a205c1e2838b0bfa486c09d84090b1a358443e8c1a878b35d41de81b31af20d5c0af815b06a215bc2b2835b0692160c2c38c1b1aba0fcc29881f503f60174675438b9b0234541de81b31af215742b7834908461ba41e28409071635f21e2c3630bf616442c0438b82be056436b87fd187505fe6ba81b31af2057c0ac801b02fe3604199838b002a024404783ff041a0f143e788171876495c6be83c98d8635c21c5c3bd083a06cc6bc800504f61c6a0bfc36302fd0cce26484d512d906ce0af815b036633ac0068058845b00ac17741b3836634543768d590052057c0ac8673143235820d9c333036611a46b641b388ca08b41ff81b304ba056c0ae80cb00221bb403b8d5d004e00cc2ae8565064607d40dd8a7909f10d8624c82f0845b08b42328333866635d2116c22d004e06cc12e86bb06c20a2c8fd85ca86c3357401381f5064508b604d8cbc836708b40d98ceb0467) (ReplayFast.packedGroup 6 0xaee15d83788c970ad415d82a083bb0ad40ee4647805a10ba322c577056e0af412b45db8bb6095a320c2d900fe014231fc2c70c7b132402646398aea0a640e3443b8cf210ec32741c7802e05a42bb81c715f2095a319c29100a118c620283848c530e8c21b4623883201621d3c47f074d187e7b280311f15013e027827880cf0ffc10680668c2717e4217876a8c071db44f944418b8211042dd410da3ee1dd40868432881f284c2dd40cb819603420b9c04b092a15d404f8173081e17ee26c805882370f7c5b9836f08ca0e7c08d44cd8b22005c0a7c14f053206d60da825a83bb08dc0cd81dc850b144456482848807074c326418b8022161413b84cd15c2099c201818a83cb0e8c0f28c0f06fd17e60e2816e82a718ac0a94255868e09522fbc031076d06160178184824f0cbc0934155853205522f9c03112f10a1600b8284813b0b6c04e4159802205622edc2bb0bb50d8600683608a43160c29044598c1211622f1c583130d100e15a84028ae70c142b945318c0a14c21dcc4bf0771126e2c8849a82b312bc0ac45e1890e0bf21abc3570bc2434c24390e68bc3122424690ca8bbb0ca402445db847a480a08dc63710c6046a2ebc59109320e522b5cb0f04a1158e52182990b26158a1fcc2a10c1a078c2b4856b0cea162c1fc44a58a6a12942af84f88113132c044865488730b844dd843903e109d626882ea8197032c22f426f84de09d402845cf802a1644430445b8b22181424c881f0f96173426c845a8b9b10542078059098212422e5c7bb234620c22e4c2630bd247922e3c60508c502364dd808d1039170e1d183250daa09422dbc2812309168e30383228b3f0b84129459d8f7a1db43da9137032e05bc031c28300c5161e1d18b0c8aff00ac1f082a687d3005c2ca81b086c3049402b430f861e30ea049c72122f2455401280e106c1024604883e901250cd619a87308afb12a409945738d4e23d22b8c95d25322e4a11dc02b047515be0df865e8ad70b3c089866e8acb0a842b1c1b5059d012e2bb804a8abb00bc15645518ce219b4196899e836b05a40da8af906f115362c2801101450e1e092838687970f7c57f83ca8a9715d42bd863c8a8f09442068b1c8a870c4c3ea454189920ba229fc57705bb0e8c16e8b9288bb10441e941f7873607dc1cc43cd8a8a0236046874886f70e941bd83cd08fe13241b8846508b9124e24983d28a73074c286406384ba018a271c27b00c50f0e23483c2899b09dc92743db9d320f7c74f417582a209dc12c82570a4e12bc0ba435184f6053a19bc74f04c109561bc8335021d07a61d18350833f0d8c4e5418587be1332056c1e9015a15d40cf8184815b07a419b83db02a20954374899f0dca155c14c84e3090202b4349425585c60952187c7e50701095619b83db241907a619b8151046a014418781e900920f6c12a829910aa1ac437241518522054229bc02f0f5d14ce305851e8a630014297c591093214b6231845f073b0e7453e85370a222b2402c44c5898a1a3a291c58d0b8225dc2de41f9802209dc0fc45218d0a17ec4c3851b0c71056e2c2815b2431017e1b1805e81470c9c0c58189056a028a228c0d908a1147e171824d84b2093412d44918c0a118422f84d90922016228ec02d025e121c3ed430387da2102159c40907c249e2126c2b3060607ca125c24b049a2d8228cc5950c99143600889828a0b15e40f881ef0316233c11b837881af1ec413f80d68a070e9474f41cb83960e8c5df41cb954641420b9c577168605ca08ac3ed03f6072a088c1110e3e045227ec00d024a17bc51a871f022113d61d581c502de12e650285a885bb11fc606837082ff117c264817e85af07c40f782dd05ae12e21ebc1c507ad13c61ef832489df10141a844db837e05ba1bed1db0f7628bc1be4493800a124a24fc57709da127c23144cd880e0a9a25cc21500a112ce26e8b42894718743f782628097012c23142afa01a12647fe40cb855e032a24fc57709da01ac2304493824a0202241c745138111662758460887f078c035807680bb094c02e81f0887309643308048886b182c93e80890b71107629b8422882715dc2304403864e028a00dc01b01590ff6599838887bb17fc5fe43c9848a16dc2fc43b98a3210fc02c43a18c0a125c231437985fe0ca40284361800a05bc1b8825d1389035e257805105ba035a1aec4a917650d6e014871686af3fb47fc84851fe10d46254837c86930ec402c433f89de49f407c884e864729a42dc82e1137609b4181c1f1065e012217dc5370ae10a162ca83e314fa14dc02c42338a7615040f1422b840608540f541cf88be073c2314227869a0aec03a4221899e0b520f2c3a306d5071e12d8257245a0bfc02840ff8386201a00dc01b01fd06ee00d8a64824f006c09341ab8036248a0c0c01b14c101ae00d806a82e7006c2a64089803602220afc01b149d057600d81c682b7006c51141598036271a09cc01b1249042600d882a81f7006c20940f7803603ea074c01b0271039600d86fa81af006c4dc40d580361b7a052c01b0e01028e00d86fc813f006c4864073803612ca024c01b009101c600d833e80cb006c181406180360bea02ec01b0509016600d809e80a3006c028404f805e000a025c01b0aea0e7429b8a7d08be1d6c31140438aea1adc135880310ae186440a869e8083))) (q (ReplayFast.packedGroup 6 0x1384230432d865a1ba20a1c30502850eee2088622850b183414241498ab20eea04ac095013205221cbc015072d1736306824c8793164430285cd0f95091612283c916322e042fa45fb96322c6c1e945f9a236428c0fd8f3a823f2d7c08f8b3c8bab003451a45d38b1a2c2a2d4c499023d169e3ea864e82ff12640bf80a688c709442068cee850b165422f828508c515e62c980a709320a1422f454984ee099a17fc25b05fe095a1ddc5570a6a0eec1ca450f89c217ea25ec03b06dd11460e185a6880f11a431043d7837a05ba1e0c4691e410cf619e82b9098a0e6a1bcc5e30c6a18da18dc3df0ba9087680184691ffd071e3068363038e1602024c217043a01241bc81f0846708cc3f84315805a3bc2188c031005e3bb2154c1bf01d505ae23b816a815f085416880508097012c0574175802205d2142c017050904f63f69179075607142a4880681d7098c13c917901c347540b78053832e097414182a08097012c2cc81650ba60c6a025c0e10aea03ac79e88391df20f5c78280e10aea03ac79e88391df2014c09e8f2d002e18e40e38f4d050607e47a1849f00963c3c23f8338827b03840758f3d1cc63c142ba88391df215dc18881bd1e86127c7878647051611bc3b9874f04ba304c12c8f4d058e18f405340eb862a0f04782805301c215d479680170c72071c7a68283027a07e47a1804b067e11fc787833901d507e6234848908a104f67a78f2d0c723d347828575038e0a0c00b813d1e86012c0efc47f07d504f6029846906b103860fc80e11e863cdc0298f050a56398a070c1f90552038479b8f431e0a121c09e82991e9904f62bb825704ba398c2fc813d1599038679b81f901c20e8c20381df1e0619e41d1850f091a072473044079e8a178478341f9880e07e47a6444d88fe12f20fcc2a9031a3cdc782848d1cc628043e48003089a3cf40fc80ea839307140e44407855215dc14c8a43034e096c20385730742132c15480e10aee0a6412d857508d61ba42a88155057e16bc0288215033115ce22b853f82260bc2203c57705520a6412d82c70ac6004c29f845f08c211fc2648f371e0a398c77c83a501e6294c7878407093e3cf229fc2a90aee119423082990ac6069c12d80050196042c5934315862a0f0601883c088f315dc09a86aa85533cb479b83111e860aa423f8e63140206f433387c8855315a423282a91cc505ee017820882e700bc2038436815f05cc057817b01d50c6e0708f4a82f73c140b980af1e5a3c7c0bd8f430636067c79b417b88f200bc016817b1e7911e60b98f1f015e3cb4731857700061f2418c846508be067c23f8b931e6d113601780ea862b02bc4258172862303847a5846906223cf418a83c086230c4479b80e11e9615d441c84531df2000c1ebc02d07830dac78743119e0a03847a5848707f50aa61d280af02e606f41b886670f7907e618e817b893e3c3a057ce6301c23d2c2bb81c3075602bc3b9876f23b61eec3f6817d076a16a42328f430cf2117c29f8f4d09323cda057c0e10b3216245a78283015e05ec0fc40af969e0a0c05740e181c23cb430780530d72055e301827881c33c1430780531cc60eac2c1857501c211940be87b5228a11e423b8f430f523cdc00b89dd08fe2aa2070c60f1cc60f5c12e805307561ae40e283c11e6e11343df872122f21fb401289c30b5203840fa8677019a18ec18882a90186055a226c60f1cc6014c2bb8acd0f5211fc22643c18c1e398c1eb825d00a609443dd88a90c72468c7a6816b1e86122410483c108a905ae2bb84610b0609642b9816a86370e8c18d84870b6a0f042b8455d86261ef225dc1bf0512197a1ebc60f00a60f5c35c43c187b213241e083d51e79113622f8f42878f2dcc1ef893882ef0d9c361413582ee0c2c09a42ed890a0b4e12891a313090a4e13982d283670b3c07c82b08327126402541739e8e161478f40eb9e5a16ac77c40538cc605cc43480eb10be014c3b8802f080e0e9421b40eb8326005c3d5866300a61dc40b98869005e03aa0c9c57903262eec330419380a61dc41f082930366014c3b8817310d200bc00b86630f5600043b5819285270a4c42f41b380a61dc41f082930366217a149c0530ee205cc434802f080e0bb4109800305261f54397844d078d0a4e017857705da303c10941b38aea014c3b883e102e61574434417382e6198a075c0eb03271e9c0de857715de05bc0fa825d03de083412b8283096e064a0b9c65b04f1014e332866305261eac14f872d02e61cbc25d885f00a60f641ea84c903661e7225dc5ab10d219942bc8017021201cc1ff820d177601e404d866082e7199432e87bd0f9212ec42f80170eb605ca25dc577074a014c1b883d908ca0f4c25d845e8527198c3d3866505260a7c8bc91370c5d19a63b587730c5d199632e87bd0f9215d41b58733005a21a441c885f0cc60e941b780bd0a1519763d3876d23aa19743d5862f0cc519763328869143e198c32e800d0cc1199e8ea876d0aee05bc6ad81968cc7198c7734665863a0dac39946638b063b92330cf4b0b063d1a0c7c00d031d197632e80028cb747543b6865b0f4d19768ea876d0f4e009c434865b8b5618bc3d5436b8aee11ac21c416b8c1a117c150863b057219740b540a1a3b61eec050836a8ca30a2c00187d10c9f1ef460b464d891202ea0dac1b504ad) (q (ReplayFast.packedGroup 6 0x119403b819189920702010c191050600840ca9030804300dc010820b0506093c15591370721082e01b85330042082c14182ab006e3a7c2d9846507b701dc252856884170a0c15580370c1a09448b1826322aa3a7c1ed85b3182e119401780771cda132406ecc6d081d0086131915504f21d0c14190351d2607fc7e6842716e60084232820b01b9183e13c91d518263f521c8c3911d3914e6819839b84c6455481a8ba11d2506461cd81910a7115264208e9a8a733f541448194832306441cd446797763c3a0c8c2790eda0a8412e83d702e207d4741824f226e0644573439b806e40c41319155080600dc128839b02f63d8a1cdc367002a2eec1cd440f802a2ec45c04403a05a40d41ef88411d2507b65a881ec87ef0f8411d8c1502f10eb623483f6873708b47844071802a01c41cd439d8b06166a1a0c3df04c645544208e9485e71214200420f89e241a20cac1ff037a3a6a0c5d04504c645545d08e9480f706fc0ff406586c62c2a01bc20f00ca00dc830826b04a2466403d904d0db23f4a03dc07b002e164c2e58064806f00dc1078195209a062c82e80650bc23f4a0c5ce99074a01940c583411fa5083e0329063041e4184234826b23320bcc507904c85e70194107906104c64554234803700f60bcc82e817d1d310bce00b859508060cf41da839f0861083e0329063006e06548268485073a14e403d4195806e067c03d4037a05e00dc0ca90611fa60bcc826806508d2038c74c4195a0be0eb4207904d032a41741078262832b0eb40ca440f875a288482e905f027e0eac74c43ad80ca06dc7e983ad209a103c2f0905c881f01ec2c98fd300ca1a142c185c1073e0fa63b38250875b288482e81c51d310bce03d82cd8b26005c0a7c607029d065e13c82631a5e1db43f684650c4a05ba0cace99074a09e4697876d08ca05bc12e85e2806f40bc831905f006e41840cb8064806f418c0ca806504c609448bc91db006e3c34166904d05023a62166ca7f00f5065674c81b70c1e01ec0e2905d0ec6163c032819504a241948ed85fd05021af482640f587d21464106828303420fac1ff80f485031214500426f84de01a20cac065032a09448ed807b07d6280414185192099099624382cc8317119414040ff88ca178a03dc0ff1d3240fc032826520c211a403d902f05e60a0c519818b20b90bce74c807b0a9240ba03dc07b05060aae0de81fe80f706f403284690c0e099c12e83d700f61dac3b4904d2346200c2c8861d0cee2194338426581fe11e430786431d3240fc032902f09c60a0c207905d075628cc518856f075a119c17982ab0cfe1e3c132440f9fa63a6430380650c7a038c20741438bc6050c4e4463d88ca09ec2f140ff9d3240fc07f9062832f11a40cb440f821241320cbc065059a06562448fd281ff103c31e906100ca11a407f905d032a40bc12791370cce065a31ec19508f240ba2b9c3ed007906560de8fd3032a304a031c1bd049e098c89b9179032e018c1eb439d85fa4172032d05b073a15a423281e31d3218f42ce8573050640fc0328a3320b9019682d80650cbb1614051c0110145019631e806520c2197412e924f058e198432f90648cc30e7482d81e30992091c82f465f8caa416a32ed05b073a40bc2b4806520c2119432e459d83c60b3c08983f880cb416c31e839d0ad2078c2b9903f08ca40bc032904d02ee16722b9c2990ae60b3a31ed0631d320194826905b073a15a423283a5253a12347e9459da0ba06fc1d1859d06e116b61d28370890311942d6444988921774240439d80ca413423f839d1d3117b68a2913706fe28940cb440f85123f4a140c2810bc50e762548a00819f160c2ff8aae80cb01940cf840e80cb019482e905b207e033c1ce859120c60f74830863d0ad1028e13b80a28b8b12dc8c8439da0ba15a40f18465073a005474c8f69042203ea067c40f20b61264067457987da0b0a067d063019e11e6008801a819f033c830440f80ca417c74c902f20ba0e661d581c5027d03ee0be91d70bd901c607d839880cb416c32f903f00ca40bc0e98ae080cb163400b856505220a54142860d0af21a74330860f16aa0a0c831847f151e0fac832813500e211e457d806500a218e41d885f10b8901c62c68a4b00e2103c23286348cbf1994817905b0c1a197a333c1b715c1199682d8e990cc706f407546618b1a0d9c1c690608273005c00881388cbf161402f40a38542028c158465d8b5a417a067d03f0c86004413b842105420c9c14e854d056e4174067863d88ca03fc74c44518c0a15e2084c58300bd019e084902f00ce40b430785c30f6506c61be8250821340d430787b300ce13c48164067a06a183c3d985750c7a40bc13185e91d261fb41d58451027e40ac0db80170212019c0d8463d8c7a3d8c81a865b805e1024152464f802e00bc2ba82ac8c7b40d430787b30aea20e48178e930756109a0c9c577032615e400a8e9320563d8c31e81c317b518f60c980151ec640d431e902f005e191e1ef817e8c7b40d43d985770932117c23280a70992207c021903a8c772654253463980a2075414e4173874605ca08ec11d081a102487e457f880a15fa07dc48f01f518d61cf8d2e80d71814230806b0b8d05fe302817e8b5f16bc0a944a388d2128a311c66b0fe619d2310d17923aa18ba2fac21f06aa0a72248c6050922) (ReplayFast.packedGroup 6 0xb1c146423b87c208ea110c021006e0884122428d88663d9a110c03705be3d9c32d9052841f088412883ff234611841f141eb87c20ab20d3c4cf05d5064e057828d00a1019e010803711de005c1b18067005e00ac0f54067802e0d8c128885310ce0a92031c06300ce0084818803709fe05ac7b5406780ce00840318037041e064c192860506ea0d9c127840307ee191c8a28429034d0c9601b8149048b4144829826322aa2e8474b4193806e40cc277860506ce064c2c04185a06a40b40c28f62841f019c031818b0041069e7b78a2b1e1d062e14c81a7059e0ba416c868900a202bc0b9c1d50331019e0318067006e0084302836714e216ac228817280cf00dc010806706ce181453882df0b06062a0cac29909ad019e22883c680c7008401b806300ce419c0ca820f209d065600b906911de0912033c063004200dc0339073032a415c83c83df030a25747b987b5095a1fd40db8586832b00dc01090790cb623bc7b94067806e018c010853900ce09443dd8403064a004c0e58a3f03290c9612887bb06ce0c945d084f11d2d0c968298325054b0f84233406780c6019c01080170aca0a14141841f08fe090c1f582a4859700bc43342a58c1a00dc83d82cb1ee9090e339821b095a090c2b641eb97763bb2033c60900c6008401b859b0b56019c0b9c1730c8e0dda0b9d06f20a605cc7b740678b36162403385ab002e18240ca81eb07be09443dd8867115212920f5c2cb1ed906567b7816b805e212a032c27b02d5018e01b81950a92065403281eb00c5092e3188e8283d700dc1ed846503d616cc2818d2e83d716cc829419580ca008401b8017032a41ac836906907be09443dd885306de00bc1cf8f6b077e0d0438641958042019403182a520f200dc840801706c607ac4338811049641f435b81948497160c12541eb838e0a541488285083e005c1b1802f0056002c7b981eb1e210de65dd8f10854b00840328063006e005c1b1860d038e0a1414183f708fe0fac5dd8f1283d7086c25686730c72011602282d103d5092e39a801f0a2a2b1209ac913049d0196010803700ca04d4031824b05490dde7b382cb805e1942152c609004200dc16f859b03170fdc12887bb22c60a940c58c16854b05ec7b7424b80ca008401b839d026b413c834840505be3dac01782a480cb008401b801700ca04d483482df048b3dac0178106831700bc3334135826a195412584ca80c700dc818818b078e00dc031903b004240d41ef82cb0d3a005c81c826304d603d4213915510ae075c122839f06e6275434785bb08ca1324209434188fe03620c5c0cf206105fe254863081b30a0c1f5407180b20ec40384063804200dc1e382df1ec6166c81a83df0c9d008601b80630316018c01b8533004205fc81580d9207a412c1bb904481b3412c267904306c60de4823895b01b20f84017834086f30d8c82584cf208a0de417581fb06833d944f38f0a81b311a406c417f80c614cc0109041208a05fc81e8341006d05fe01b83df0c0a12640e7817f0b9e00bc7b2411ba0a2046c83a42e98c0e154412d411b86ee41ba031c0210c6a14cc01b806305d2198408d803685d3112c082833b206d018e03186350042181c29982e90416093c89b827b04ce0a0c1c842e98c0e112c81d810500ce09848f6827b01060b1c35186b514360ba2031c5330c6a0084332803700c6198408dc4cf0c0e103a031c26300c64554405811b1d3d198683d866120fd036606c88fc881f082c207464787be094427887bb10823a72277c4ef205918d601086350c8e40c22a4d04f20d20f7c12887bb0a91191e303820b1d3518d629980210c8e18d401b86050cda094410585b323b6119474b8b7508bd19b61058e9e8c6b126430286348c8f00dc81a83c70c0a00dc3238499005e073c2e78f628293126430280a7039e117c0a48c568c6b15a40e784650c6a175a316c62d049d055e0ab824f04c644dc8bc862f1d3913be1d184ee8ccf022c1884665806e40d413082510ffe1eec330811b206d198623485a180762dca201d06f20a20f7c20285a11d39032620280c8878f098c8aa840286f30f7c1bc8465078e036c35a825d139117b614185ec8c5b205c316465f84a2476c3188fce8c431efc31087c88c4b06dc50a420b84f21db40de82ab01bb356c0b740218a6600dc01080dd0416415c840907906ef09448b1826b2332098c8aa84cf07be1b2c1b783771909082e84084cf04a2458c5268f11001a05ec51a8f7281bb14cc010844b006e037482580b106be40f41289163149a3c2c0068a351eca00bc215904481bb14cc01080dd006e082c135919906be32142448fd0841700dc179905881bb0374299820b004118761f0802b10a5082e1058037099e09448b18a4d04be396474f800d085628d4252c02f1cd9118623f8c84881f0cec750420b806e41ec2d9846920fe018c75240dd8a66008422580372076041406e835f2059037681a83df085608ec0178f090baa3d8a010c037004240e483580dd20ae077e83c83df04c645544208ea281bb412406e82a920e5065618d8bbb03f63c4206ec0370c1a41e41ef826304a216cc8aa916308ca305c230802f099203747b9402180424104299819520560a0c8258037208a16cc232860d03bd065601090410a6606520efc1df08bd0656815904520960b3c16380370b66))))) (q (q (q (ReplayFast.packedGroup 6 0x406a156cb4f1efd076609a84ef03fd04e635b831a80cb076409c845100ca0ab221ec3eb20450ab604481d90b2a005c30681b5052a0a441568271895e014413882d105610ab61de81d9055a14f409e843d0062076400b8595020d10f600b860d0b2a06d4141828508fe11442a484b9204210f480f45499f8610f47e043dd8ad2183403f83dd08e21a4c3ab862280cb11dc1ee848f0c1a0194271827b1345150e2b4886d072914f630683228a07183428145378c1a0b8453489270281031e1f0826322aa0a9c063836e8a6b08340d0452f97763baa282c20d018112fe0078bf083b3013c09c8f8f04a21eec7c88ba11ce1063e3c9836e827312fc09c83bd031e0bbc017861e831f12fc2c282ef005600bc77882070e3207640c744dd87c217ca25fc59901120ab225cc017050a159423f828306710d162d390ee851b0194146418b8b1e062a15ac2b50c710b06168864084ab0d1412a42278582089a004c5930011108e2c68a4a815f086405741c78b2a071a17dc53505f50206002808086231814297414f8b26053a15dc02b0621001e0038504803f019400f4237846e0aea03fc60700fd010e2bb804280e3123c03843e387c629f4211855713b90d2626a82d4855b0d241568f8f005e183432890ea855b165400b856505060a143a38451077a11fc1e582ad0a6e12e419c83eb1f7912e61f5901a879718341b382e10b722f9c005434987960d247bb865b21150d261de860d0b1a0d2424c85c70ad2119425c82ad039e12fc1ca44b98ad2043e30684e505c216e453480c514ba043a1a4c3cb077a18341a482ad006212e47cb831d0b4e43ca25cc03109aa10ec2158f908877135421d434989ba15a40f183490992119425c802f0d5d1376306847f009e3e5c7ca80d914d110e632d8fe487970ef43068439055a00c41e584dd0ca23f1226ec58d002e1594141828508fe114430683eb0ca23f0a1e5c58d002e1594141828508fe0ef419c83cb0ab60ffc5608ac500ee119426e902307be2dcc8ab88c289bb12c469143cb850a11fc2c680170aca0a0c19c803108a218341cf83cb0ca2408a1e5c03109aa0f2c1f590208873163400b8565052a183421c44bf873e15741b843498b1a15a40f18395097e139426e83488a733e1c19c8fea8a6f407419c8fbe8a3f15643d0451b8062134416a4447888e125404841eb805607aa038c58d092a01c2281c02b042512de33485030f7612da109c0030faa0f845268c150425145600188328a07188450044f1804e3cd2274c211081a18b2173c2e7071217bc52b84e90e9113be33b915289d700c420744b987fe0b5225bc47f181a16b2252c5291f31119e25b8c1288c30b1c22cc4c901e510ee2a1853688271344207c40505a907de2af81f68807080c02843db86c6174a1e3c031005a21221cec3650ba6034a1cdc3771d590e4601382ee86fb00a40168eee86ef0e940d8432584a20c168d191db090a196217bc3a506f90bae2c6883885bf3b7c3618ee084d3000c229424b84be39720efc20b1ce5065e1d5813e82af00b4177412d805a1712069c459103e182427580a7092a034a08fc1bd096e326a069c11f0a361ac42d486aa819300b40694067832e075401080370192019c202812d02ae0d7c0f4830482af412c2c982f3210104b60ea815705bd019e01b8197027a075401081df054a190c1259059025a165c0e082eb058e10cc033424b819200840ef82a5032e04f42ca80b100aa3f3a0efc0c9006e065c0ea80210496077c2c8826322f2093c89b862f1d2d077e134826322f2093c89b81de84d30bdc0df824f226e098c8bc862f1d4a133c13481c085ef41d441f8fd6849704f40cb81d5004215ec08282f7207640cc36b824b058e0702125c25b01060a0c21d9036819300dc09e81d52062092c06490668497075409e906720620084827824b0b2206fc307906a860b410c2c99072854b0a9482b859520910bde81685912071092e8208595209d09160158f1083bf18bc751419783be008209ec13d006e00842c88593055a0b7c1548245207904f601b8021055a0b7c125813d048a415a09ec24b055a0b7c010803704c615ec2ba82451d2e0eac0e2813d032d092e17b82df055a00842ca904904c616542bd85751d2a0eac0e2813d04950bde15682a905bf00dc1cd82ad83aa40cc0108037055a410c2ca8402855b15ec1058e9c854b164c2c8903c832f065c82a424b832e411a122c3a30af609442a991db08ca117c23f8aea83bf15ec28f41d5804216342c5858f006e077c0ea80210b1615ec122820b1d45091601b82450af6094410591db04950a3600f873501060c1447a42458b1a15ec1058e968443084461d41d5804216342c581d5006d077e81e865f20910756816903904a2476c3188fcc839712a428541858532181c095c26704b6029617482bf05b202bc05281988237156c0fb853d0ace108a033cf671eea0d7c7b540638d1e2d5417b4039852a0292010c1df00c60084033812b044200dc1ba86070532099c12d82ff05d2097416c8677057e02bc0288199036e07540b781cb0972046a004c14f001200e2095c06706ea077c010803709fe0612033c06303be008401b822100ce414c09584ff1ece00bc215422183be065401041df80c6088401b82f303bd08860318021006e019c82b822120b204ac82981c10cb6) (ReplayFast.packedGroup 6 0x70c72d404586c61834023858d0036005429680710ac212545dd8475168612cc28b8045016a095c12d826d05b2012425a8144808f006c00a8047012201841b1917d1776033404c813d011e0ccc79f408f80c2006c023801506c62eec8be8091019a0264306808f211e034c86f408f81f60824281876b0ee63d2430a8f2280c305d4030406d82a20322030c01b0a66011c048847f00c201c4047813d00da037c04b860d04163a24144818281bf14cc01880ef01be13542158fe50dae0824144865281df006c306858d006200542a1810704163a3206fc01b002a0d8c5dd80310c1a19441098f4e80db011c0488061003601c4047813d06c6158424a801500da011413c83f117763ca2036c047027a1634022803100360054083806d04a1023e30684b2808b163400d801517e2086c0e384ad01de023c14a82b5008a052a048c01b002a14cc30681e30ad2144419182fb09f10186023801b0a66005423f8061031a026409e8091012e011c1c7813c8123011c00d80150a6618341b1838f012204ec1058e8881232eec0484097a15604ec7ef4091a23e403c7a081bf02690186023801b002a033404c813d00c20e3c84240618036011c00a8533019a026404b81e10346024486c80611d6e07144b7409787060522048c0470036005406680990a5204f2023c01b002a2fc4306841707a647dc2e6832309c208cc0488097008e110c610409985c2050404c83ca819b006c00a85950436071c25682430ada107c11e8a6a816b037c20f80cd04da0a741a3832f016a023a0c1c3eb1db1052600d8015091e111a09dc28907d504d60148466825b09e48ea82891826189409a40fb80620912069c3f71e61029e01480368147003c8da406da08a0196018820880c31b5c870404387c22bfc526401b81a6010c09d801a80bf0f9477e401b8086006c02f404380da017a00dc06100ca03ec7d8805f093214c405380a30ad2006c26484651f5a010c7d540fb80be197407d411f805a00da07dc08901f606340a4805e81f703ec032811f21b2437c24c860504a21eec22f846502fa3ada08fc06500be114400b82510412009c25f8f3e81f7190c069c05f00c301840c140c9852a09c2031c0170b2a0f8a030c19f00bf047c031805f019201847c240c980be047c031836301a603242e68061087e0b1c7e584c901f616341c68fc3048e3f1a07dc06105523ef2064c05f00c6047c030812d1f29017e08f806300be14cc0e78f8680bf047c0e780d3023e018c02f83c51ee9017e03180d3019218341b185cd05b23d8407d8fbf0b1a017c1c682ef011600a477e40fb85120634321841b0975032608f806301a6073c0968f9680c7047c1e2811f00c60324120828504223fa40648063023e126418d85691fc6119407d8e84850b1734030843f058e116481c4241823e0324120860d0422259c0d0828307fe096c0c891f68483047c1e28063019214cc81d82411fd504ee2c88499014e0c6c15740c9823e018c06482510f76055c81584ed153601dc1ec8a668193047c03180f70c1a165400b8285036a04ec23f828301920fac2ca80170ac63fa425c9038819314e481d4063823e18341b180c90b1a0e7418d80630b9a10fc096838d058e132416d8355072a03cc8149021048e40921cad08120f2091c83e4355864e07041058e9085b7155c0e083dc80c70c6c2c6860d09da2a6c24f813b00ee078c247849502220ee422080c50366018c345825705b60a7218dc39d0b1a1264053856909b20f242eb8c4b0729032608f860d025a03242e6832300c210fc16382d90992155c1aa802d01e60c6a1aac32320e608446c786f90ede07d48bc81ef09b6087c12e835514b5155e82480f31ff1032609680d3023e173421f82c70992070421f84c90b9a0b64163860d06460f742ab901d01923f622abc32307ba190c079828920ea15bc20dca3104ba07d412b85f503dd0f767fd80f32095068e4e681a30dc50f16276843e855f13841ee41cf8b9a10fc0c8c2c7032104b600b860d0b2a06d414885cd015e01ca069c11f078a034a08fc53d00ca04f408f8f7b1fbe073c84282af215212642ce828302590abe7ef81cf210a0906144812c839f165425c411f827a01941578241023e3ebc2998591093200ec0e7411f827a00b408f85910b1a437c20d911c823f04f4016831d0f7a02240e7849921be047c76b41cf8c1a073a120c2af00ca21747ab8f8b05120902157c06506ea165400b8563050a155c7d784b9055d155e14280170c1a16540da828308fe01942ab83eb01123ec22abc285002e18342ca81b5050611fc032833907d614cc80740938126098a155c595000a0aac04f445b8b2a0ec6039809f041a0ffc0d0413b893e04ea1cac3b10a1d01862c884990c0a029c22d845f09c20f4c1ca8c4b00c114160e283ab0125131626285bc855701cc1ff850484830aac73a412f825e09022a9c6052151030619c89bd018105d6306817503050a361e2828c88430a0c4b343278512259a032c0890aa601940c683bd0293060c32e81488307028c30682770842004412b8327053a0d3432586450306004413b8323040e01d21b8c03b06e1052624c80a70b22052427283dc8aa70ef413c83130a9314f409e45438c1a0ef41278279226e1db41898ae7004208342dc8b0714d513be1ef85f6839f073c2a1431b8836)) (q (ReplayFast.packedGroup 6 0xe610d80130e1a12b42f58038844300c42374213899201520f4c4c50b7d06ae18e852482c70aac51b4099805602620afc57b0645054e170824d0af620e2086c0170b2a01cc0918759013e08540d583cd0b3e1fdc31940f987f6426a063c21b1375023600a841701720bec117404d8c1a0b8453485b901f2295c2728a5c809714cc02583bd009a023406382f90279031e29e804c811b10141de853d027a00c418982451d65012e1ba810d016a012c04690ab1ef642147ef80c70d36162c033836b09d102360258375021a02d42cc804d0c1a0d9c21f85cd09da1324163808d02a6162c4fe86c30442057c12381e91f021a6c845415f860a1ee434d8f8282a7012c026843f09da13242e682c7011a043414e8152811b0a3c81d404b80960232063cfdf210a04ec854408d84260132025c375021a02d42cc804d0c1a0d9c21f85cd09da132408982c702c6162c4fe86c305de031c1108029009604dc248815f0a1e1304335404b811a091c02540c7a07600a40638f24844340d412387b282c701340b183771d61058e2e682c7087e13240e0860d04863aca0a9cfcd207240ac81d848d051247440b187de821b0134306810d0552054c7bd802d0442019c854829914d10aa6086804d02a60abc7bd82212152062c31490a2844304d47ef4153809a10fc2e684ed09920b1c08982210013164c0c5829914860bc4004815305d10886110828f053b07047c280f31fd10a3e7c380f31fd5088681c81c120750436026810d21563f7c1108eaa847b135419842139fbe3aac1d282430afa154a0e1c2510f760c0a09bc3ef08b904d6246854681f713b4035408d9e4200a481b404d809a02347f080fb2162428429985a300ce041427540fba142101424685332166127411e8a4700cd036629a89ba811b0e6c026c533009a02342d18067020a0cec06c85b1071e3f7a06cc375080a0abc7ef90a709fe121c05a908508aa162c2c1868504261f62046c28f090e0aa4046810500a902361fd808d06be0c42046c2e12156429c30080d904b5013604680fb081a14cc303824d058e168c1de836506ea04d405a86c304a200d43a98feb1f9a134c02641358c0e002414c859304ce154412e86770c56128c01a8fe681f714cc20680fb064a055c81c40fb864626ec300820d01f600d47f440fb890a0fec18790c4811b02342998f8706ca03ec7c285a31ec6134c19d8f830d8604d47bf40fb8a663e1c24283fb1f0618041268323058e3d8c2698136811b0dd41de810d016a16642998365011a168c4fe86c304a2468c07d83ff006a3fac7e689a90f7103ee8fb84c906761d9422a408d821a0c1c20c83ff0a6602340e190c71fd203ec81c41c38a660dd41de80b506ca121468183fb08ca070c300838d049a0b6413d84e30a960ae414e408d8646023430084c9068d0c1e086853323ee13241838601068f0cec0e143078a66093416383070b6a0e9475981371d610c1e7f581371fd1070e7f390c3218a070c846410d8246004c50f821b021a07bc4dd814508220c1a1a1c81304a10cbe234857286370df41ad8f08862342ac17990c6860b4224361908c83870a24182883d03850be6258801c85b70b842f7413b891a04ea16ac60106450b4e0618389046a087c1a183fc855f10142068f7a8553431c3f490a8825304a427b428f9fc23fa47f5835f1fbd0a167bb80271e2909c61d18240848b1f243ea87bd06f5090e1d28241849e45141bf8c0f06e108f6246830e8443004c11e90a9091a280417e87c5214620ec110423d8026158a119c37307020f641ff83d084431f7c2c782830ac9084e2f682e8842310140e541e986ca1f1c2c041e58b1e0e320f0c2c70105071e1d2846280fb0d8403e8a56838712143ef414b84ce052c17441b1881a08820d1c4850a8d065e300814082eb0a0c2cf41618c1a0584238826d0905052e12e86770c350506191806681ab0f9c12840c98a1e11c4248404d819201347f282471fd5032681b804d1fcd02d606480b521260354851844b074614cc08285b51fbd035685183a306ba168c85440b58192035405a90970a6605020a4c40d005a10da0a0d0bb20663f8c09fc48705a502d606a80b50192170c754902d2132070c299909f09a617a4128826319062ce40ff91a30fda47b41068283130a16940f9847f0cee1924163909d07ea1a9209ac25123b617842148f5081f7134c2d840d5816a032406a80fb212d041e14184e281f714cc85d85a30eb242e44dd832303ea12141068601061e42dc1ff90b507a60f6417c40d581aa09e48ea85a3213a26ec1068ae71fb903562d189bb041a0e8c1ae8b3903863ac2064c0c90a7a0352077c3a506e1035684a90a10b8642b2064c0b50192428c75581c3032e4292064c0b50192425481680d51ef23f7464189670e9e0a0c167863f087d035630680df213a03bc2e680c785a201fc16080d5018d03be0698f1681bf14cc0e7909e81a70ccc81640c9816a03248568ead0752070c09f90ae819b15ac2268370819303241bb8eae81931834127825103d245143dd83ff051e0792063c20303dd02d6842908321123a9c1d481b0808711a402140998c760b5204bc38f00cd010e1f0803c808300ac26783e100862e1402040918056031a047c5cb04a101c626981c080c311a428a404587be26fa00dc01b002a0c4402240479e3a) (q (ReplayFast.packedGroup 6 0x176030803500ba402432d901080bb04d4020c03500c20104299805d220e43ec88482990c0e10ec534904e80bb018401a804100ba05341668017081244a41ef818f073e046c1df405d859a445a020c16b0a6600d403090fb223203d413c81b70eda0c740b6830102dd00d601a804100ba018c1088e6a80c70174195804080bb00d40308f57008200d4030805d1f5e39d429583511f59017601a806100b9010601a806300823d52031c061006a01047ab80630056005c1b1852e80c7018401a853300823d5c1078f60808300d403080630082164c3038299029e099c12d82ff002e097473984d714d20b641748067057e00c428d80af00a2184c0b9811c808314cc031803500e63e8c7e583630b2a005c0208bbb1df501ce299848900c600d4030805507f6134426781971f91018e01a80611f32005c0a78faf00bb14cc7d8848907d60fec14184e31f5900d6027805d00c200d40e38e88806b018402e8035032a0a64303825b058e018c28e82e100cd018e1478a690292019a01ac05d00c6018401a406383460176031806100ba01cc7fe90050c0e0a6413a809394d2019a039c017029e018429982fb002e053c806405d80c6018402e80730126027c88181a72229027e303829904b629a416381d5026203ca049c195086a0c14881407380c6017403085330622013c87e910307560714049814e80bb01cc0b58595002e053c02e8291052a018476b809f06d60b8489181ad1e7e08ac028826f12e60cf408b409f82ae0752039c017029e0184299830f002e053c177802f223a0e64891406380c601840af82b880c701cc0318061013e14cc1859006813f01840b58017013e483c28c81690432075c0c9409f85c6190c14a900f01ea098c0db82b5033645e40b682d11141018e039806100c60bc41838311034e43fc1cc90fc80c7018400b806308fe14cc04f851902d2079c57c859f020f2174033409f802e0a0c21e82510596060c1cc900a80e701842448073013e1654083409f813e01cc03082db0912190c091805da41e146410c81d700b9048e1b1838d002e0a0c19e833900ce0dac4dd8215022f066c291409f80e601842448107002e027a083c30704a20fec26381970435027e321806302ae019c1708117137501ce244806109ae182c141833902810186030810700e60aa47cd40738b2a005c039809f059a14cc10683ff1f6e06847dc41078246041c03083771d15048e083806102463ffc00b814f2025048e0838061024604347ff412380c2041c2999015045e0bbc016904e820f018408381350a6604ac1bb8ee0820f01842998107029a048c0c291068247005c0a7810d02c641aa083c179024609e43b6831d209e03644dd875909ce08543a481f50fee041a0bcc01705de00b4086906d04a20824016845b209d05362ca8593220d0186299806102f204ac06a81e505460cd40a641e59ebe0bb47b041798a6604ac0308547090a0ddc198414d824626ec3ac80d9042a07d426484e708aa05343eb87f722f2041e0288171052209742cf40d9937620741e691f680c30184038c2990c0e096c1338593032a0292030c061020e3e8c2998fa506ca05e403880d882f3122416283fb1f3a07947d041078a6605e47e580170b2a04340da809f1ee6180420a84d31f8e256c083850882f314cc0bc80170b2a0ec47b0417986aa122400b8595013e0ec420a8fc908d21934554810787b20e7c0fb835a80c314cc0838061200a14cc030810702f201c63009007064609347e882c700e105e62998061020e0366803821d04a205e48d183d915a60f4c7e883ff01b10186299810700c20d5400b8595011e4092030c3550a66041c030834708d209443dd91a3076a0dcc1cf83d9077e11fc34b844e80c3005c2ca8061002e16541d89026820f041c1a9911506c2415c4dd82e106461804888846908a60ebc00183cd004e28e21b0c31d0446114c163808322210d4e0b1801706ca04340da860120fa114c001802706f1058e00b8162820f03041a9848900aa0fec26491f7141210942a2881d20b2415408383ea86a703041a9435b821a27621a9c35306ab18040dac595002e06d41488073015e09321a9c48907f60d1e00b85950762043483f40c1891200b419c84a703f20a0c26980c109c6444a060c595002e03041ff809e82570a64303859302550cd62428f5e83933ea40e48e748663035474743119ce63b0c0d38ecc861f3b5c0d38ee8858b122402a82c509a619e47b382d51f410b6e1288055099204c416d817a8617069c7fe4307809e4412182c27503a90c0e10681f514d50c06033825d03ea167c0cd8a6a85f7069c814405d815e0172171c2cd06c6163c1c682e285e309e418e843500cd0b8e30582e309ae2d8414a89eb0616141a16ec7bd0f920b7215cc15700cd0abe1218e74819310040e6840e806b103401a900c80d7032403542ab881a142a153c405054d0aa61bb8e7685470ddc736429d86ce2eea147c3a51db10916849802f05161f4446183df213108fe27985610a260d4a0bdc20902f613c2117c595002e0ec2030c02d00c1045e00d8335022e0bec15184a10ace107210dc17b2201033e2c780ce835b0fb427d403b807622a20a2c5e70b7d031e00e8ece807342ac0488f248027086c00980c7007215ec2c7843303de0c0416c8145047e014414885db0359) (ReplayFast.packedGroup 6 0x2f2c2138f6e818310140fe81cd080102f613c82ef07e200ac01b40af8d6e039c131408d88ee45d42868735011a17fc0a3830d11e902460088277010a0394052857704b2095c1688075056e0242052c01104ee0294042c0a3040e15dc04240a581ca09fc0528091812201d2052c01104fa089c0c4409f878e0aec01b409b88d206aa049c46901dd02465138526811b11dc2db4089805e00ac77b406383b61614008832900c608dc2ee81868103162c76b407980360232039c34d02c101c630382c080c7076c0ae4061801a06e202ec01b16ed00d6843800980260012000c001001200d2027c43f0b9a132423940098a66012c0008f791cde002413c91d5000a00047bb84e30c020a0c08482ac801300040048f7b06863e0a01cc26322aa0dcc1ec854107a900260008f87099e000419d8f8280030024000804b000a421c01c8157206100e62d190b1064e013a00bc5550a3d00060028001002e00e402e4017800a000400b82d500bb055c815401780020014848804b2106423402e908508d20ebc20a801703562b2c81584fd079e124a02ec0050002069c848403985ce00e2000c0010842138a023c00d024a0e1c15b8526800314cc0004039800a0b4a000c001034e0eb486240018002429c85584691d5606ac033815f06d64294135837106d21adc401839f21462f5c30c825d0cee167c2e081dd137500060258009000200e413c80471fce0c9c18e90c30b4640da023c2510f7611a4565837307b20f4c1ea8493010210540944039a136427c84c86b708d2094413c826b234647544018ad317ae40b412e89bb0916167a000c04b00ba000486290c1065e3c92000c00107223c7a000c2510072000479040398d6e011c2c6826b04a2200c4b3828300720004193814b1e45011e1288bdb0002011a02ed09b1e2e11a42b990988073000477f4017800a0a1413440098036012c0048017213a03ec816844b087e1734230804e802f006c06f40098096006c1224005800a005c00480359efa006c0258f78801300e40048035000a006c02e81572059017e21f84610b99017600d800500724274306833f14d201cc1a0909e809f3f8400d8fdc807300d414c86070b26005c0028039059e022424b807f06a2132c0c5832d10d500e630384cd212900d6002804a802f01c42258009800a012c0048f7906c6005c01a8f7b177602447774035800a3e140258f79000a14cc1178f86801300140258009212a427401a902d05c227e404180f8806b001413a9093000a14cc0608fdc801300141b18017001200d401c8ead21422eec01784091e360acc1f0809b0f9e1f34396872700f20c0c5034039800a002401a8363002e2eec29982e1010600e485481a7218d00e601c84391fbd00e61778359004e0f0201ac10d001300140048067006a4284204802d069214cc8594035800a0024033801706c614cc0828bbb007200b401a81a7071642a201ac2751fbd002600b800515960c6c29981b50c0200d40b18009206100d67f4822f1fd500260b1903903f240da002c03500be0a641678563000a18340448009009e115c030400980be164c14c80350c1a0b3c02e85511486022415f80af033216bc0db80090cee11fc12e8393027a088400d8f990316072202fc0350a7a00d4004805d00be018c09e80931eae0be47b0409380363d52031cf5f039e3d8202fc03500be04f400480630c1a09e418982ae80c7006c252405f801200d404980630c1a09448ed843f0b9a017c26482c7019e027c1388fbc813f0e1405e809e80bf024c004826123da00d421f85cd09920b1c02f8fcb1f860b247e3405f806a1734163843f0992002412891db0c1a0e141ff83d307b2027c2c7839303823dd4045805e813f12340e085711f7d018e00d80631f45024e07b803480c710fc2e681911f49018608580ca801300d429e803500c2022423f8299059e290c12e85930012065417482bf015e06640db82310f7e45e40b74061820e0184004803500c611fc0f184c90ad2119407b840d0cae0e942e682c71d220704747408985320b3c29f81e280c300d403082990b3a125c14c82cf148606540c5832d06a20552030c0350a7a0182039c569021e078a030c061001200d4031847f0ad2078c23284c90b9a0b1c079840d0cae0e9475140638a8e0022030c1350013017400483bd006a14f409e802f0c1a006c189843b0b4e443a020c01b200d002601a801b00ba01047fe8061003610fc2e6811300124012020c05d006a006c02080632206290c2c9829905d20974761867709ea062c87e4063808201740318034809f013c03b40638036063421f85cd099213b416380f3054a415c52182990149010602e8035008209e418e85488083006c21f85cd05c2132416380f30081018600d843f0b9a132416381c1200d01760448034809f290c1d080c5022101060e09058806b00d40208f59008200d40308fa70a663ee4027817f1f6e0a64303840500ba29a47b5405d936e0d22027c041006a3e6c00b859506c601847d382510c3a2eec77a404180c6013c020803500c2017430382992012405411e809280bb00d4027805d2025018e027805d006a0654809404f80c200d4020806300ba013c88c91170c0e0a642068a6900ce00b418e84370faa0e94063406380ba00d403080630082018421a806723f20c82031c195222d)))) (q (q (ReplayFast.packedGroup 6 0x3fdc00c83a50afa04dc03590f4806f00dc7974047801e011a02bc3c521ca168c87a8ff704260362023c277010900fe29990f7001a181c2d1807f208e093426982c700e2080c0f780e9047201b402b802d020500de75e90ef07da070c8688533012201e4846802589f601b2011c0ff01ba009401b908500463fba012c02521b900de01f90d7006e038486e403f806e4374046801b0222432201bc0ff02ca009404990c8804b11a401f9085002209dc02380370136009412b82590a9a436418c8eb6807f00fc32180a6807f11a401f90df03f23fba01fc08f007d029e23490df0c0e212c01fc03f04ba0092023c0a7008e3ca451a80fa808f023c0238256814f09dc842825d08d200fc7f781f90b46437a047c60721be180486e80cd21923fbc04781f88137026c30590e081371a5422580ed0162180419d90dc811f026c794802700da00542bd801b21ae180404790dc807f026c01f80bf01b5026e2ea806d005a038a01fcf2903f6436a012c25704b2029c02385d50209008e75b80c50136044c217829f000643243b587230f7a0d8c2c8827b023611942f190d9075607141b789c3004600fc01286831e51046e75b817d071a4362062cfef21be122427182830a660fac870409b818a432400d90d702ca020c04d80a785c2029c79440dd818a4322066cfef21ba03fc23480cc818b3adc1d28375018a435c0498d2f08d2037486e41139096024e8428eb701c2024c86e41119d6e17f41214105823e01b207fc0c521ad03ee1c8806c81c700dc173801681c3037475b801112f645d479481f501c228d403640e1822608a206ed0c91d6e09ec1d2835d21be3fbc2f080e301fe4362066c0e31d6d031600d90c9018a0e9475b40c580360334864409b9d6e436c842809b0732436204dc53321c23adc07d90c90baa01b400b81d50136088c0f090dc815b02b486b40c18096420a057c3df219d02b61ef90e280ef159c347843080db046c7c6806d1f163e4403b812b05ca3d942a784cf086a3e5a03bc11b1f1a3e440368f8b0b420db403b84651eca29144c440779f2201b47c583df02363e341f9836d1f2e27fc7b2406d82363e342998f971f2201dc0568ef100da04ac23480af04ba04945898387098611f42aa84df022102b608d8f8d065e030203bc11b1f1a14cc7cb82511eca134c19d812b00da00a4104406d82363e3403b8f8904a2476c0568f9500da3e3c2f08f52815b046c7c682811ce101de4bd8001015a3e5473880771f2e0f6c0828f90815b3e4405680011ce201b408240ad86ca1d8203bc11b1f1a09848f6807709a63d9405680c185aa04aa056c11b1f1a11a41ac8f5280ef07044ea82c7010604ac35b8f9080db18f40368f8902363e341328f5280db18f403680531f1501b608d8f8d13223e5c3088f9080a7162c2c1808304f646bc0a1401d87be0302002c06d003a00140bb812a800b01b400e80050236024400080530c1a082c73d405380a601b400e8005012218340628129056216e4163813d1eea0474123405380da00740298005800a074c05640538c1a046c094809105620a8400082c70506014c35b807704c6098412781ff101647b489b81670d4244cc2ec85d080a70244000801b018a3e9406e8fb100a63a0206ec60d019300c4328401d8192007408d40c980da18340ad8004803b183400d801d0122077c000401d81ba04ac04880010c1a082c13087d123da038473a80c51d02183400e80c9027a00ac0268e5481c30314740804f1cf503760488001003601b430680c50b06082c1308e731d0239fc3e88a0b0dae03ac12081b7073e048c03680c51d02006c7398e75003a101409e85df02be051203dc0910002082c13180e11cf101b603d811b000a06a403d811b00da001203dc28d003604ac0a08283029201ec7ce80dd026204d206ec01b02820a0c03d8f9d04a20374026814680f7024403d800082630244000860d04c201ec09891ed009e3eea0a4c091109600020a3c0910002098c8bc860d01963bdc1fb8fa882830a840488001031a1834271812b0252098c8bc80cb1f7504d6048813d0062024400080cf1f5104c6062801b1f4a03141388fbe825704ac7c98091085a0002095c0b31f42067c00240b382563ed412891db1cfa0e940598f5c82573d7473e83a50afa3f1c30282428253097403b84a90122000412e812908fe120422f4129818a006c7d28a01018a3a0203bc11b015e119403b84c9048e0b1c167828304c609e48ea9179012200040b881f503d9046e00d8f890c1a046a091c43f0322093208ec4c9087d046e1218e70818b031400d8f9f003603dc0628f9904f216842328c2906263d9a062c60902361004064847f0062302c062411b81ee182415740ad82a2158c14c8a43033206ec16780ad0892055206bc5ab01ad045e30684b6822700cc05f410f85a20892086d13304ba05d202fc3c500be4162085c5a3006d041e025909e80f3054c03c40e983de03a40f840cf8c1a033a082c3991f1d03ee1d283e8802f006c0068125002e08fc27e40f981aa3fca07ac3991d6903be87b86c321d9039e6b98396805300a47b280271e1500a6014831480a70bdc02940e1a2f2032a06fc6010211014e3b9876b037a014c1eb40dd8f76476c27681e300ee11fc2328232819f06fc16e876d01c1032e0df80dd00f5031e3228050818b) (q (ReplayFast.packedGroup 6 0x104123900080471734163843f0992000c299860d0036002c1058ecd03823b2a005c43f09c2183419185cd00e2002c035401d8b9a0b1c21f84c90a66024400d909f051a426c1239098802f013403340138a6601e2008c091031a162450e400f85a20b6401b400b8ace10fc26c80ab042e0eec04a400984c645e40fd83ed0ae605c430b82f4800f097c001c2ef000600240018011002e001c2d58047013d001e00184af003a004c103800f0e32028c003918100160a1c0ce805105b20402009c003002e0044009809e803b05440014017800612bc00b858f03a60074102802300a208640d7829b0a1a008c2c281d30b1e07a4222807717a1008e2c2804310e61114218401d8006005c2c28159043225d200bc00302a2000c16b800301ae000c10381f50022005c00e80271cbe09448ed82ab033e05ea00ecfa91de615e47d54017805600bc0448ef907be0b0a001c00308f2000c16a8011012e008a001c01d0006005c82080250022008c05682a7005600b200bc011004600c4001801d004a02b41534003800600a401280110046104c00b4029804a00440118031002f0cac7e74003806a005c0088023007a00a406183c3000500d60b28011004600d4128838f00ce004401180b7009a3c0201ac01100460cac012c035002200fc01280670a52008a01ac03b00690096008802305c210d400180250022008c02284cf12b6020c00b40458022008c01a801d06c6011402b90410062017429983b70005017600e801100460f845dd8f2a80af004400e8084808b004400e802300ba14cc017800305161f4402280852081011600e8011004602b42f9403f814e00d60088023015e00440118035207a007418b90ca806b004401f8022803b007400d90cf006a000c008802309de40f401fc04d045a3c9a01ac0110046007400d8609067e032481e40298022008c1ef8045040e422a012c04d0089007600e86050022008c20281cb1d7e10042468e86803b00741218eba803b004400e8022802300fc00880f70006006c21f85cd051a13241638017048e433c1bb8eba802300a401f836500223cac0238035009a2eec02b90412196217402e4011805200fc87183ed005200fc8718011006a14cc02b90cb00f2009475c4011805200fc87181650022018c51e8eb90386024a031c03f01f50166205821f04ba249c2cf4029807e00a2021c1d10b1e021a01fc091001100a61b28043007e0164170826304a2018c04d80691d2a189c21784690052005c5dd8601021214148214069863e01b2031c533000609448d1805905c2010c01f844b06ca189c234801700c626141ab86c300d20ddc06a8e8680d3433407a90ce80c740f406a8fce80b30934300807c8087029c021853301ca018a021c5330006010c2c289fd06ee3afc17680e51d29010e07c83a304a202842348479002d00fe01d80c0805b01347954003805a008c01f802d0046000c04e90d4807f08b4799402d805a016486a8043002e09ec034803f05c2412a04ec2111d81010e86a801b21d2000c2348042807f000c01f402d805a43a201fc3331e6500b600d90d506ee3b02001c02d000643b2016c0b1003643a42ea806d009a412c016800d08d2005c232827b010603441638119025e3fea001c36317763fec00d801500da00fc011802f00061ef404e90f9014a2dcc87940a58b32006c874836308d203ba04ec023005e43a404e838a807f3fec00d90e9007e43e41ac846901be005a01fc01500da006c87485a32096014c0168269007d010e86a90e9014a43e402190ed01630da476040439d82010c053c165007502961ac8ffa813b0134058405981aa3fea021c58b21223ccc00d90e900b2005c021802321e60fb40d680bb074e01b202cd0f30d0a160c8488f33035a01b400a849b0766108c02c852108f6097431b86b5022a43ca04dc41701722a2c26483d9097a09ac1cf919901cd00ee04d8a350022026c04e8023146a3a9c0068f15002a0f8401d858d03d5027604d8ea715160bac1ec803b8076422204dc091000102660d081a50381024e0489094811f0244033407588d23a82031d0d5008e018c1008205002209dc03a80a508d6031a031d0cf008e3c9c8ba81f103de005c03186b707da1724866403d88d200f2046ced503d63992043c8730b790216011804d086a057c1708f2b21d2020c042801721963ae441683e103d60174503872b102204e487140578a6643a402b8085804615fc795804d208202b42fb405784a20bdc75c404d809a0494170834f00ae295c29d81f31596021c3a44061877a013402bc125086a0b841a78a570a7613cc288851300c22c4c25582bd04e6080c0288255137501363068125013a0d9c5dd8057009901f61a1801680e729ac1b581810b7d015e14985b905c209b4201807c80ab043c21f81370a1e01cc01bc051040603a200bc0370046021402b90d10036439402a9047086a43dc267823b002e3cba042c05721a2006c8728055208e10d487b80370046133c0af8015010a0264797408580ae1754868405780aa411c21a90f7006e008c02b90e506be168c87a405780aa14f48234055806e008c7fb805521a20c24872860d062600c41a240558036439401b8023062e0f7c8774037810a439401b803f21ea14cc87b8ff700aa134c02b9046807f0cdc01f4085806e006c14e90d11d7a) (ReplayFast.packedGroup 5 0x74005801f0a523b0a00fc2510122424c02680652059002e001801d04a209e48d1804d007211a400f8023000e180c763800b00a63b22011c533077a02440c680b5213e3f7484d898500a6048200fc091205a001c74b401d803e008c048801d1e2d008e01180250053000c3ac89bb03ea083413c840b23aa0432012c0030122168c16a89bb1fba427484d820d080d008e04880d3000e0ccc74b401f800a004604980070021007612580028033000c006c00b001a00147628019000a100400e848d1dc100760028e8a80330014767400b801a006400e801f0122002a00fc0911d8614cc76c82ed002d007600680190122007476184850a660bf476c82ed06ba3b44033839f06d6057c0968e88803b0bcc72e853300560f841f98ecc803300347658ed706563a3a006c00d00320cc47654019800a3b82006c003001a00442998ecd0dae320c50591ed00320ffc04c85e509a608344dd8e96803347dc1e984c907b2474401e82c701063b22008c0051d89003600283250a663b8c09d8e8a800b000c0488005077a09e4189806704c645e400c8605001a004400dca6904ba0a0c0b8830319a900660018091000a0ef4177803100ce063429b40118c1a16e2006c091000a0ef400d8533020e012c1289163001a3c5c26e8a4d011e132417081b2801b024400283bd00170944030806500cd0016048801d00960034299860d06460944003800b000a3a941f28e688017000c2e682d9087e13643068323031a006c1b3805500322eea002c003001a043c29980f1003e09ac42b824f226e451400382790b9a0b1c21f84c90c1a0c8c00e801b06ce0014008800b004a04cc5738289091a0e7c10681d903de008c5e84025872a0fc4733400b821e14cc078801f0b9a0b1c21f84c9038240940279020800b0034299843f09c21734196801d00160014206824f228a000c1c0847f08420fe2011c5f10bf5003600e80910096009474480030122009400e80cf04f203ac0db80291cbe0134033826b1006043c0118533063a00147688ed9069604ec0408ed91da61adc006800302763b5c03f814b024e0a5c02882030152016c23682488053183400e800304820e7c07581b704f21db4128810f019e0244019802904ba09b40b881f50bf20f94033815f00e629a2014c2510c1a02442dc802787ca019a012c6630005008e1468003003a045c76a401d803600740018091212618341058ec2803b14cc21f85cd05a2007447a801e803b00742e682c7087e132430683230a66006c011905522260704888800b200603cc0024023804600142e682c7087e132430683230a66006c012805f01e6091c82940258036))) (q (ReplayFast.packedGroup 4 0x7c303801b002a094418f83e5071e395473a89fd0212022a00fc003001a094413c801f114e39fc07e8e6a803f000c7368ea300de3a0a00dc091001a00041308a0b04a2468c13c85330016007c010801b00523a8c752800b0362000a00dc533001a0244000827904a2468c005801f0042098c8bc8e6d1cfe006c242860107f602ca010c31d1d02278c73f401b8006006c2dc401f8c0e000c006800b0122168c00a858b003e008406a8e82803f000c00686070b46005413c831d071e39d41a1805302550056131917901220004065825100f60c7c74e400d800614cc00a80790016003412880d50b46181c03f824d001e395c1f28e82802b000c128801f002a002c0068023065608b472b40239cbe0f9408540158122007c12880231cbe009c00f8015004a0942011c091003e005412891630046019c012c2e102be020c2e5808c804713444078a4d1cc5007e2ea800b0a66007c76c832b1d21007e048804d00ce0e3c09f8e88803b00140338ee30bee3b3a00bc0051dba0f7c767401180123b72003c0030122001c000801105c226ec106827923aa44cc141825304da0122008c0170022002c0478091000202f417780310baa3c6200bc5330022002c0488079000e0002008c091000e012a005c0050022002c00e8091002e0074005801f000e) (q (ReplayFast.packedGroup 2 0x2416f4015801a000404885330c86005400c8013002f005c00e4015800a000413c800d1d36004618e8e76801b001404880011d5a0b8402680831cc2004476f4001801a00541708003012200040c6875903e607d411a8058802b006c0018091001a007c30380150042019c01c810900e90086001800d0122) (ReplayFast.packedGroup 1 0x1c002800104f2003474d8011000a000400a8ee100fe181c006800301223ab42998edd002e0d94009824d0016003c2808e611db6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38950 : (runProg 6 (evenMask 217) (s38950,get4 s38950 0) p38950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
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
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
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
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38950 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3774,(R (R Z7365 u75 75) u118 118),(R u1 Z13 1)⟩,⟨(R u85 Z1122 85),Z5042,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 Z1980 55),Z5757,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6578,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z333,Z4013,Z7488,Z333⟩,⟨(R u74 Z1353 74),Z5230,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2193,Z5854,Z2193,Z2193⟩,⟨Z3077,(R Z6747 u68 68),Z3077,Z3077⟩⟩,⟨⟨(R Z639 u9 9),Z4445,Z7773,(R Z639 u9 9)⟩,⟨(R u96 Z1547 96),Z5391,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),Z6074,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,(R Z6919 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z927,Z4775,Z927,Z927⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5572,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6290 u75 75),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3528,(R Z7090 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3825,(R (R Z7390 u75 75) u118 118),Z161⟩,⟨Z1201,Z5070,Z1201,Z1201⟩,⟨(R Z2026 u119 119),Z5782,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2978,Z6624,Z2978,Z2978⟩⟩,⟨⟨Z372,Z4148,Z7539,Z372⟩,⟨(R u32 Z1414 32),Z5272,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2238 u75 75),Z5870,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6790 u68 68),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4569,(R Z7809 u118 118),Z695⟩,⟨(R u32 Z1580 32),Z5414,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),Z6115,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3351,Z6956,Z3351,Z3351⟩⟩,⟨⟨Z970,Z4843,Z970,Z970⟩,⟨(R u34 Z1819 34),Z5644,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2648,Z6338,Z2648,Z2648⟩,⟨Z3595,Z7142,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z267,Z3859,Z7416,Z267⟩,⟨(R u96 Z1242 96),Z5138,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z5807,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2998,Z6672,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z502 74),Z4233,(R Z7560 u118 118),(R u74 Z502 74)⟩,⟨(R u96 Z1456 96),Z5307,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R Z5970 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3176,(R Z6817 u68 68),Z3176,Z3176⟩⟩,⟨⟨Z747,Z4645,Z747,Z747⟩,⟨(R u32 Z1642 32),Z5490,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6146,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3428,Z7015,Z3428,Z3428⟩⟩,⟨⟨Z996,Z4898,Z996,Z996⟩,⟨Z1880,Z5694,Z1880,Z1880⟩,⟨Z2678,Z6378,Z2678,Z2678⟩,⟨Z3644,(R Z7164 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z300,Z3879,Z7465,Z300⟩,⟨(R (R Z1328 u10 10) u25 25),Z5184,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2134 u73 73),Z5830,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3041,(R Z6724 u68 68),Z3041,Z3041⟩⟩,⟨⟨Z565,Z4345,Z7611,Z565⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5359,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2332,(R Z6024 u68 68),Z2332,Z2332⟩,⟨Z3234,(R Z6867 u68 68),Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4721,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1658 96),Z5548,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),(R Z6242 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,(R Z7067 u75 75),Z3467,Z3467⟩⟩,⟨⟨(R Z1038 u68 68),Z4943,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u34 Z1931 34),Z5726,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6422,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3706,(R Z7313 u75 75),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7370 u75 75),(R u65 Z27 65)⟩,⟨(R u85 Z1129 85),Z5055,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u55 Z1993 55),Z5762,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2936 113),Z6590,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z344,Z4033,Z7495,Z344⟩,⟨Z1380,Z5248,Z1380,Z1380⟩,⟨Z2205,Z5858,Z2205,Z2205⟩,⟨Z3087,(R (R Z6771 u68 68) u75 75),Z3087,Z3087⟩⟩,⟨⟨Z648,Z4489,Z7781,Z648⟩,⟨(R u96 Z1557 96),Z5399,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6084 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z6932,Z3322,Z3322⟩⟩,⟨⟨(R Z933 u81 81),Z4780,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1799,Z5580,Z1799,Z1799⟩,⟨(R (R Z2574 u98 98) u118 118),Z6298,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3539,Z7098,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3830,(R Z7397 u75 75),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z5078,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z5787,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2986,Z6632,Z2986,Z2986⟩⟩,⟨⟨Z382,Z4173,Z7544,Z382⟩,⟨(R u32 Z1425 32),Z5283,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z5895,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,(R Z6797 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z715 74),Z4593,(R Z7825 u118 118),(R u74 Z715 74)⟩,⟨(R u96 Z1600 96),Z5434,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),Z6119,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,Z6963,Z3375,Z3375⟩⟩,⟨⟨Z980,Z4850,Z980,Z980⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R (R Z2652 u50 50) u51 51),Z6346,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3616,Z7146,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z287,Z3863,Z7421,Z287⟩,⟨Z1250,Z5144,Z1250,Z1250⟩,⟨(R u112 Z2076 112),Z5812,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R Z6686 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4245,Z7597,(R u74 (R Z506 u73 73) 74)⟩,⟨Z1482,Z5330,Z1482,Z1482⟩,⟨Z2295,(R Z5996 u68 68),Z2295,Z2295⟩,⟨Z3182,(R Z6853 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R Z773 u75 75),Z4677,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1646 96),Z5503,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z6151 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7025,Z3436,Z3436⟩⟩,⟨⟨Z1011,Z4904,Z1011,Z1011⟩,⟨(R (R Z1894 u33 33) u53 53),Z5699,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2749,Z6390,Z2749,Z2749⟩,⟨Z3651,Z7171,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z308,Z3886,(R Z7469 u118 118),Z308⟩,⟨(R Z1333 u10 10),Z5189,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u34 Z2144 34),Z5834,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3045,(R Z6730 u68 68),Z3045,Z3045⟩⟩,⟨⟨(R Z591 u10 10),Z4361,Z7617,(R Z591 u10 10)⟩,⟨Z1519,Z5368,Z1519,Z1519⟩,⟨Z2337,Z6032,Z2337,Z2337⟩,⟨(R Z3261 u119 119),(R Z6883 u68 68),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z904 u2 2),Z4741,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u34 Z1723 34),Z5555,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2482 112),(R Z6262 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,Z7074,Z3493,Z3493⟩⟩,⟨⟨(R u85 Z1070 85),Z4992,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u34 Z1941 34),Z5733,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u55 Z2841 55),(R Z6430 u118 118),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3758,(R Z7318 u75 75),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3816,(R (R Z7378 u75 75) u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u55 Z1167 55),Z5061,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2007,Z5767,Z2007,Z2007⟩,⟨Z2958,Z6598,Z2958,Z2958⟩⟩,⟨⟨(R Z348 u69 69),Z4097,Z7500,(R Z348 u69 69)⟩,⟨(R u89 Z1388 89),Z5257,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2218,Z5862,Z2218,Z2218⟩,⟨Z3103,(R (R Z6778 u68 68) u75 75),Z3103,Z3103⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4509,Z7794,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z5406,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6098,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,Z6944,Z3326,Z3326⟩⟩,⟨⟨(R Z957 u3 3),Z4793,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1810,Z5585,Z1810,Z1810⟩,⟨(R u113 Z2615 113),Z6318,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3566,(R Z7102 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3848,Z7404,(R u1 Z212 1)⟩,⟨(R u32 Z1219 32),Z5097,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),Z5793,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2990,Z6644,Z2990,Z2990⟩⟩,⟨⟨Z403,Z4193,Z7550,Z403⟩,⟨(R u32 Z1432 32),Z5293,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z5946,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3156 u117 117),(R Z6804 u68 68),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z736,Z4613,Z736,Z736⟩,⟨(R u96 Z1604 96),Z5473,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),Z6137,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3388,Z6969,Z3388,Z3388⟩⟩,⟨⟨(R Z985 u81 81),Z4865,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1850,Z5671,Z1850,Z1850⟩,⟨Z2670,Z6351,Z2670,Z2670⟩,⟨Z3620,Z7151,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z291,Z3867,Z7455,Z291⟩,⟨(R u89 Z1293 89),Z5148,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5816,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6710,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4289,Z7602,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5336,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2313,(R Z6004 u68 68),Z2313,Z2313⟩,⟨(R Z3208 u118 118),(R Z6857 u68 68),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4697,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5524,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2467 48),Z6162,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3446,(R Z7054 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z1017,Z4916,Z1017,Z1017⟩,⟨(R Z1919 u69 69),Z5707,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6397,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3665,(R Z7298 u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z315,Z3973,Z7476,Z315⟩,⟨(R u89 Z1338 89),Z5202,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u74 Z2166 74),Z5843,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3049,(R Z6735 u68 68),Z3049,Z3049⟩⟩,⟨⟨Z621,Z4397,(R Z7625 u118 118),Z621⟩,⟨(R u32 Z1523 32),Z5376,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,Z6046,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6888,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4751,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5560,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2487 112),(R Z6270 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,Z7079,Z3500,Z3500⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5003,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,Z5742,Z1959,Z1959⟩,⟨Z2885,Z6442,Z2885,Z2885⟩,⟨Z3762,(R Z7325 u75 75),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3821,(R Z7385 u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u85 Z1185 85),Z5066,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2018,Z5777,Z2018,Z2018⟩,⟨(R (R Z2967 u50 50) u57 57),Z6608,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4121,(R Z7534 u118 118),Z353⟩,⟨(R u89 Z1401 89),Z5266,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2229,Z5866,Z2229,Z2229⟩,⟨Z3109,(R Z6785 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z671,Z4537,Z7802,Z671⟩,⟨(R u32 Z1576 32),Z5410,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z6110,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,Z6951,Z3333,Z3333⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4828,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1814,Z5621,Z1814,Z1814⟩,⟨Z2628,Z6326,Z2628,Z2628⟩,⟨Z3575,Z7137,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z256,Z3854,Z7409,Z256⟩,⟨(R u96 Z1235 96),Z5127,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z5799,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2994,(R Z6656 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z498 74),Z4209,Z7555,(R u74 Z498 74)⟩,⟨(R u96 Z1446 96),Z5303,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R Z5958 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,(R Z6811 u68 68),Z3165,Z3165⟩⟩,⟨⟨Z740,Z4628,Z740,Z740⟩,⟨(R u96 Z1608 96),Z5480,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),Z6141,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,Z7007,Z3397,Z3397⟩⟩,⟨⟨Z990,Z4875,Z990,Z990⟩,⟨(R Z1869 u68 68),Z5684,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2674,Z6370,Z2674,Z2674⟩,⟨Z3637,Z7157,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3871,Z7460,(R Z295 u69 69)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5163,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2121,Z5826,Z2121,Z2121⟩,⟨Z3031,(R Z6716 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z531,Z4317,Z7606,Z531⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5353,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2326,(R (R Z6012 u68 68) u118 118),Z2326,Z2326⟩,⟨(R u55 Z3225 55),(R Z6862 u68 68),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4713,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5540,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),(R Z6234 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,(R Z7061 u75 75),Z3455,Z3455⟩⟩,⟨⟨Z1028,Z4932,Z1028,Z1028⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨(R u55 Z2796 55),Z6414,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3699,(R Z7306 u75 75),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3993,(R Z7481 u118 118),(R Z323 u3 3)⟩,⟨(R u89 Z1342 89),Z5217,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u74 Z2178 74),Z5849,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3054,(R Z6742 u68 68),Z3054,Z3054⟩⟩,⟨⟨Z628,Z4413,Z7632,Z628⟩,⟨(R u32 Z1533 32),Z5381,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z6051,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6896 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z923,Z4763,Z923,Z923⟩,⟨(R (R Z1786 u33 33) u51 51),Z5564,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2509 113),(R Z6282 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3510,Z7086,Z3510,Z3510⟩⟩,⟨⟨Z1113,Z5020,Z1113,Z1113⟩,⟨(R Z1974 u118 118),Z5746,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2892 u118 118),Z6570,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3767,(R Z7330 u75 75),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3793,(R Z7367 u75 75),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u85 Z1124 85),Z5043,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u55 Z1983 55),Z5758,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u113 Z2930 113),Z6580,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z335,Z4017,Z7492,Z335⟩,⟨Z1360,Z5231,Z1360,Z1360⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨Z3078,(R (R Z6764 u68 68) u75 75),Z3078,Z3078⟩⟩,⟨⟨(R Z643 u9 9),Z4449,Z7774,(R Z643 u9 9)⟩,⟨(R u96 Z1548 96),Z5393,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z6076,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,(R Z6925 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R Z930 u81 81),Z4776,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1796,Z5573,Z1796,Z1796⟩,⟨(R u113 Z2550 113),(R Z6292 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,Z7092,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3827,(R (R Z7391 u75 75) u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z5071,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2027 u119 119),Z5783,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2982,Z6626,Z2982,Z2982⟩⟩,⟨⟨Z377,Z4153,Z7540,Z377⟩,⟨(R u32 Z1418 32),Z5274,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2239 u75 75),Z5871,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6791 u68 68),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4573,(R Z7810 u118 118),(R Z697 u10 10)⟩,⟨(R u32 Z1581 32),Z5415,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),Z6116,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3352,Z6957,Z3352,Z3352⟩⟩,⟨⟨Z971,Z4846,Z971,Z971⟩,⟨(R u34 Z1821 34),Z5646,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6340,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3613,Z7143,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3860,Z7417,(R Z270 u2 2)⟩,⟨(R u96 Z1244 96),Z5141,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z5809,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R Z6680 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z503 74),Z4236,Z7564,(R u74 Z503 74)⟩,⟨(R u96 Z1457 96),Z5308,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R Z5974 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3177,(R Z6848 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z748,Z4657,Z748,Z748⟩,⟨(R u96 Z1643 96),Z5498,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6148,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3430,(R Z7017 u118 118),Z3430,Z3430⟩⟩,⟨⟨Z999,Z4900,Z999,Z999⟩,⟨Z1886,Z5695,Z1886,Z1886⟩,⟨Z2679,Z6380,Z2679,Z2679⟩,⟨Z3645,(R Z7165 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z302,Z3880,Z7466,Z302⟩,⟨(R Z1329 u25 25),Z5185,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2135 u73 73),Z5831,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3042,(R (R Z6726 u68 68) u118 118),Z3042,Z3042⟩⟩,⟨⟨Z573,Z4349,(R Z7613 u118 118),Z573⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5360,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2333,(R Z6026 u68 68),Z2333,Z2333⟩,⟨(R Z3258 u119 119),(R Z6868 u68 68),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4725,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2479 112),(R Z6244 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,Z7068,Z3488,Z3488⟩⟩,⟨⟨(R Z1039 u68 68),Z4951,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1932,Z5727,Z1932,Z1932⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6424,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3708,(R Z7314 u75 75),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3810,(R Z7371 u75 75),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z1147 u118 118),Z5056,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u55 Z1994 55),Z5763,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6592,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z345,Z4037,(R Z7496 u118 118),Z345⟩,⟨(R Z1381 u25 25),Z5252,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2207,Z5859,Z2207,Z2207⟩,⟨Z3093,(R (R Z6772 u68 68) u75 75),Z3093,Z3093⟩⟩,⟨⟨Z654,Z4493,(R Z7782 u118 118),Z654⟩,⟨(R u96 Z1558 96),Z5403,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),Z6092,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z6933,Z3323,Z3323⟩⟩,⟨⟨(R Z934 u81 81),Z4785,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1800,Z5581,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6300,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3540,Z7099,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3842,Z7398,(R u1 Z201 1)⟩,⟨(R u32 Z1215 32),Z5083,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z5788,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2987,(R Z6634 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z389,Z4177,Z7545,Z389⟩,⟨(R u32 Z1426 32),Z5284,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z5930,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u117 117),(R Z6798 u68 68),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z721,Z4601,(R Z7834 u118 118),Z721⟩,⟨(R u96 Z1601 96),Z5453,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z6120,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3378,Z6964,Z3378,Z3378⟩⟩,⟨⟨Z982,Z4854,Z982,Z982⟩,⟨(R u34 Z1834 34),Z5666,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2664,Z6348,Z2664,Z2664⟩,⟨Z3617,(R Z7147 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z288,Z3864,Z7422,Z288⟩,⟨(R u89 Z1281 89),Z5145,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z5813,Z2083,Z2083⟩,⟨Z3018,(R Z6688 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4249,Z7598,(R u74 (R Z507 u73 73) 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5332,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2303,(R Z5998 u68 68),Z2303,Z2303⟩,⟨Z3184,(R Z6854 u68 68),Z3184,Z3184⟩⟩,⟨⟨Z774,Z4681,Z774,Z774⟩,⟨(R u96 Z1647 96),Z5505,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2461 48),(R Z6152 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R Z7028 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z1014,Z4910,Z1014,Z1014⟩,⟨(R (R Z1896 u33 33) u53 53),Z5702,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2750,Z6392,Z2750,Z2750⟩,⟨Z3656,Z7172,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z309,Z3894,Z7472,Z309⟩,⟨(R u89 Z1335 89),Z5192,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u34 Z2150 34),Z5835,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3046,(R (R Z6732 u68 68) u75 75),Z3046,Z3046⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4365,(R Z7618 u118 118),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1520 32),Z5369,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,(R Z6038 u75 75),Z2338,Z2338⟩,⟨(R Z3262 u119 119),(R Z6885 u75 75),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z905 u50 50),Z4742,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5556,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6264 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,Z7075,Z3495,Z3495⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4996,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u34 Z1942 34),Z5738,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u55 Z2843 55),(R Z6432 u118 118),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3759,(R Z7319 u75 75),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3817,(R Z7381 u75 75),(R u65 Z126 65)⟩,⟨(R Z1169 u21 21),Z5062,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2010,Z5774,Z2010,Z2010⟩,⟨Z2959,Z6600,Z2959,Z2959⟩⟩,⟨⟨(R Z349 u69 69),Z4101,Z7531,(R Z349 u69 69)⟩,⟨(R u89 Z1390 89),Z5263,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2223,Z5863,Z2223,Z2223⟩,⟨Z3104,(R Z6779 u68 68),Z3104,Z3104⟩⟩,⟨⟨(R Z668 u69 69),Z4512,Z7795,(R Z668 u69 69)⟩,⟨(R u32 Z1573 32),Z5407,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),Z6100,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,Z6945,Z3327,Z3327⟩⟩,⟨⟨(R Z958 u51 51),Z4803,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1811,Z5586,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6320,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3569,Z7104,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z247,Z3849,Z7405,Z247⟩,⟨(R u32 Z1221 32),Z5104,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z5794,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2991,Z6648,Z2991,Z2991⟩⟩,⟨⟨(R Z404 u68 68),Z4197,Z7551,(R Z404 u68 68)⟩,⟨(R u96 Z1440 96),Z5298,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z5950,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3157 u117 117),(R Z6805 u68 68),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z737,Z4617,Z737,Z737⟩,⟨(R u96 Z1605 96),Z5474,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),Z6138,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,Z6970,Z3393,Z3393⟩⟩,⟨⟨(R Z986 u81 81),Z4870,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1852,Z5679,Z1852,Z1852⟩,⟨Z2671,Z6352,Z2671,Z2671⟩,⟨Z3632,(R Z7153 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z292,Z3868,(R Z7456 u118 118),Z292⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5151,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5823,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6712,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4293,Z7603,Z518⟩,⟨(R u89 Z1498 89),Z5337,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2314,(R Z6006 u68 68),Z2314,Z2314⟩,⟨(R Z3210 u118 118),(R (R Z6858 u68 68) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4701,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5526,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),Z6164,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3447,(R Z7055 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z1019,Z4921,Z1019,Z1019⟩,⟨(R (R Z1920 u69 69) u117 117),Z5712,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6398,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3668,(R Z7299 u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z316,Z3977,Z7477,Z316⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5203,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2168,Z5845,Z2168,Z2168⟩,⟨Z3050,(R Z6739 u68 68),Z3050,Z3050⟩⟩,⟨⟨Z622,Z4401,(R Z7626 u118 118),Z622⟩,⟨(R u32 Z1530 32),Z5377,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,Z6048,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6893,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z920,Z4757,Z920,Z920⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5561,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6272 u75 75),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3505,Z7080,Z3505,Z3505⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5007,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5743,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6444,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3763,(R Z7326 u75 75),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3822,(R Z7386 u75 75),Z158⟩,⟨(R u85 Z1186 85),Z5067,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2021,Z5778,Z2021,Z2021⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6610 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4124,Z7536,Z354⟩,⟨Z1404,Z5267,Z1404,Z1404⟩,⟨Z2232,Z5867,Z2232,Z2232⟩,⟨Z3115,(R Z6786 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z679,Z4545,(R Z7803 u118 118),Z679⟩,⟨(R u32 Z1577 32),Z5411,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),Z6112,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z6952,Z3335,Z3335⟩⟩,⟨⟨Z967,Z4829,Z967,Z967⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,⟨Z2645,Z6328,Z2645,Z2645⟩,⟨Z3577,Z7138,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z261,Z3855,Z7410,Z261⟩,⟨(R u96 Z1236 96),Z5128,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z5801,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2995,Z6664,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z499 74),Z4217,Z7556,(R u74 Z499 74)⟩,⟨(R u96 Z1450 96),Z5304,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R Z5960 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3166,(R (R Z6813 u68 68) u118 118),Z3166,Z3166⟩⟩,⟨⟨Z741,Z4629,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5482,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),Z6142,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,Z7010,Z3424,Z3424⟩⟩,⟨⟨Z991,Z4882,Z991,Z991⟩,⟨(R (R Z1870 u68 68) u98 98),Z5686,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2675,Z6372,Z2675,Z2675⟩,⟨Z3639,(R Z7158 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3874,Z7461,(R Z296 u69 69)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5164,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2130,Z5827,Z2130,Z2130⟩,⟨Z3032,(R Z6717 u68 68),Z3032,Z3032⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4333,(R Z7607 u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1504 89),Z5355,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2327,(R Z6018 u68 68),Z2327,Z2327⟩,⟨(R u55 Z3226 55),(R Z6863 u68 68),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4716,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5541,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),(R Z6236 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,(R (R Z7063 u75 75) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z1030,Z4938,Z1030,Z1030⟩,⟨(R u34 Z1925 34),Z5721,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u55 Z2797 55),Z6416,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3701,(R Z7307 u75 75),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3997,(R Z7482 u118 118),(R Z326 u3 3)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5221,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u74 Z2181 74),Z5851,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3055,(R (R Z6743 u68 68) u118 118),Z3055,Z3055⟩⟩,⟨⟨Z632,Z4417,Z7769,Z632⟩,⟨(R u32 Z1534 32),Z5386,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,Z6066,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6899,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z924,Z4768,Z924,Z924⟩,⟨(R (R Z1787 u3 3) u33 33),Z5565,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2512 113),(R Z6284 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3512,Z7087,Z3512,Z3512⟩⟩,⟨⟨Z1114,Z5024,Z1114,Z1114⟩,⟨(R (R Z1975 u98 98) u118 118),Z5747,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),Z6572,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3769,(R Z7331 u75 75),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R Z7368 u75 75),(R u65 Z19 65)⟩,⟨(R u85 Z1126 85),Z5046,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 Z1989 55),Z5759,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2933 113),(R Z6582 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z336,Z4025,Z7493,Z336⟩,⟨Z1368,Z5234,Z1368,Z1368⟩,⟨Z2203,Z5856,Z2203,Z2203⟩,⟨Z3080,(R (R Z6765 u68 68) u75 75),Z3080,Z3080⟩⟩,⟨⟨(R Z644 u9 9),Z4461,Z7775,(R Z644 u9 9)⟩,⟨(R u96 Z1549 96),Z5394,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6078,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R (R Z6927 u75 75) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z931 u81 81),Z4778,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1797,Z5574,Z1797,Z1797⟩,⟨(R u113 Z2552 113),Z6294,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3536,Z7093,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3828,(R Z7395 u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z5072,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2028 u119 119),Z5784,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2984,Z6628,Z2984,Z2984⟩⟩,⟨⟨Z378,Z4169,(R Z7541 u118 118),Z378⟩,⟨(R u32 Z1419 32),Z5280,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2240 u75 75),Z5872,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6792 u68 68),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4577,(R Z7818 u118 118),(R u74 Z702 74)⟩,⟨(R u32 Z1582 32),Z5416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6117,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,Z6958,Z3359,Z3359⟩⟩,⟨⟨Z972,Z4848,Z972,Z972⟩,⟨(R u34 Z1822 34),Z5649,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6342,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3614,Z7144,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z285,Z3861,(R Z7418 u118 118),Z285⟩,⟨(R u96 Z1245 96),Z5142,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z5810,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,(R Z6682 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z504 74),Z4237,Z7565,(R u74 Z504 74)⟩,⟨(R u96 Z1458 96),Z5309,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z5978 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3180,(R Z6849 u68 68),Z3180,Z3180⟩⟩,⟨⟨Z749,Z4669,Z749,Z749⟩,⟨(R u96 Z1644 96),Z5499,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),(R Z6149 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3433,Z7019,Z3433,Z3433⟩⟩,⟨⟨Z1005,Z4901,Z1005,Z1005⟩,⟨(R (R Z1892 u33 33) u53 53),Z5697,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2680,(R Z6382 u118 118),Z2680,Z2680⟩,⟨Z3647,(R Z7166 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z303,Z3881,Z7467,Z303⟩,⟨(R (R Z1330 u10 10) u25 25),Z5186,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2136,Z5832,Z2136,Z2136⟩,⟨Z3043,(R Z6728 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R Z588 u10 10),Z4353,Z7615,(R Z588 u10 10)⟩,⟨(R u89 Z1511 89),Z5362,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2334,(R Z6028 u68 68),Z2334,Z2334⟩,⟨(R Z3259 u119 119),(R (R Z6869 u68 68) u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z883,Z4729,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5551,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2480 112),(R Z6258 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,Z7069,Z3489,Z3489⟩⟩,⟨⟨(R Z1040 u68 68),Z4957,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1934,Z5730,Z1934,Z1934⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6426,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3739,(R (R Z7315 u75 75) u118 118),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3811,(R Z7375 u75 75),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1148,Z5058,Z1148,Z1148⟩,⟨(R u55 Z1996 55),Z5764,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6594,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z346,Z4041,Z7498,Z346⟩,⟨(R Z1382 u25 25),Z5253,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2209,Z5860,Z2209,Z2209⟩,⟨Z3100,(R (R (R Z6774 u68 68) u75 75) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z660,Z4501,(R Z7788 u118 118),Z660⟩,⟨(R u96 Z1559 96),Z5404,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z6094,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z6938,Z3324,Z3324⟩⟩,⟨⟨Z936,Z4789,Z936,Z936⟩,⟨Z1808,Z5582,Z1808,Z1808⟩,⟨(R u113 Z2604 113),Z6314,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3542,Z7100,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3845,Z7402,(R u1 Z205 1)⟩,⟨(R u32 Z1216 32),Z5092,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z5789,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,(R Z6636 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z395,Z4181,Z7546,Z395⟩,⟨(R u32 Z1430 32),Z5288,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z5934 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3153 u117 117),(R Z6799 u68 68),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z724,Z4605,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5459,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),Z6134,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,(R Z6966 u118 118),Z3384,Z3384⟩⟩,⟨⟨(R Z983 u81 81),Z4859,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1837,Z5668,Z1837,Z1837⟩,⟨Z2668,Z6349,Z2668,Z2668⟩,⟨Z3618,Z7149,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z289,Z3865,Z7453,Z289⟩,⟨(R u89 Z1284 89),Z5146,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2084,Z5814,Z2084,Z2084⟩,⟨(R (R Z3020 u51 51) u57 57),Z6704,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4277,Z7599,(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5334,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2311,(R Z6000 u68 68),Z2311,Z2311⟩,⟨(R Z3206 u118 118),(R Z6855 u68 68),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z775 u75 75),Z4689,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1648 96),Z5508,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2462 48),Z6158,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3443,(R Z7029 u118 118),Z3443,Z3443⟩⟩,⟨⟨Z1015,Z4911,Z1015,Z1015⟩,⟨(R (R Z1897 u33 33) u53 53),Z5704,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2754,Z6394,Z2754,Z2754⟩,⟨Z3661,(R Z7293 u75 75),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z310,Z3902,Z7473,Z310⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5196,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u34 Z2153 34),Z5836,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3047,(R Z6733 u68 68),Z3047,Z3047⟩⟩,⟨⟨Z618,Z4385,Z7622,Z618⟩,⟨(R u32 Z1521 32),Z5370,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,Z6042,Z2339,Z2339⟩,⟨Z3264,Z6886,Z3264,Z3264⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4745,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5557,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2484 112),(R Z6266 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,Z7076,Z3496,Z3496⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5001,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u34 Z1943 34),Z5740,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u55 Z2844 55),Z6438,(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3760,(R Z7323 u75 75),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3818,(R Z7382 u75 75),(R u65 Z127 65)⟩,⟨(R u85 Z1175 85),Z5063,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2014,Z5775,Z2014,Z2014⟩,⟨Z2962,Z6602,Z2962,Z2962⟩⟩,⟨⟨(R Z350 u69 69),Z4113,Z7532,(R Z350 u69 69)⟩,⟨(R u89 Z1397 89),Z5264,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2226,Z5864,Z2226,Z2226⟩,⟨Z3105,(R Z6780 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4533,Z7796,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z5408,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R Z6106 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z6946,Z3328,Z3328⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4822,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1812,Z5597,Z1812,Z1812⟩,⟨(R u113 Z2617 113),Z6322,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,Z7105,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z249,Z3852,(R Z7406 u118 118),Z249⟩,⟨(R u96 Z1229 96),Z5105,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z5797,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2992,Z6650,Z2992,Z2992⟩⟩,⟨⟨(R Z405 u68 68),Z4201,(R Z7552 u118 118),(R Z405 u68 68)⟩,⟨(R u96 Z1444 96),Z5299,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R Z5954 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z6809 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z738,Z4620,Z738,Z738⟩,⟨(R u96 Z1606 96),Z5476,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),Z6139,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,Z7001,Z3394,Z3394⟩⟩,⟨⟨(R Z988 u81 81),Z4871,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1865 u98 98),Z5681,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2672,Z6366,Z2672,Z2672⟩,⟨Z3633,Z7155,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z293,Z3869,Z7458,Z293⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5152,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5824,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3026,(R Z6713 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z519,Z4301,Z7604,Z519⟩,⟨(R u89 Z1499 89),Z5338,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2315,(R Z6008 u68 68),Z2315,Z2315⟩,⟨Z3211,(R Z6860 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4705,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5529,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),Z6166,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3451,(R Z7059 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z1022,Z4926,Z1022,Z1022⟩,⟨(R (R Z1922 u69 69) u117 117),Z5713,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6399,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3670,(R Z7300 u75 75),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z320,Z3981,Z7478,Z320⟩,⟨(R u89 Z1340 89),Z5211,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u74 Z2169 74),Z5847,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3051,(R Z6740 u68 68),Z3051,Z3051⟩⟩,⟨⟨Z626,Z4405,Z7630,Z626⟩,⟨(R u32 Z1531 32),Z5378,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,Z6049,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6894,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z921,Z4758,Z921,Z921⟩,⟨Z1765,Z5562,Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R (R Z6274 u75 75) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,Z7081,Z3506,Z3506⟩⟩,⟨⟨Z1095,Z5015,Z1095,Z1095⟩,⟨(R Z1972 u98 98),Z5744,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6446,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3764,(R (R Z7327 u75 75) u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3823,(R Z7387 u75 75),Z159⟩,⟨(R u85 Z1188 85),Z5068,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2024 u119 119),Z5779,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6612 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4129,Z7537,Z356⟩,⟨(R Z1411 u75 75),Z5269,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2236,Z5868,Z2236,Z2236⟩,⟨Z3121,(R Z6787 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z680,Z4549,Z7806,Z680⟩,⟨(R u32 Z1578 32),Z5412,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),Z6113,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,Z6953,Z3337,Z3337⟩⟩,⟨⟨Z968,Z4839,Z968,Z968⟩,⟨Z1817,Z5634,Z1817,Z1817⟩,⟨Z2646,(R Z6330 u118 118),Z2646,Z2646⟩,⟨Z3589,Z7139,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z262,Z3856,Z7414,Z262⟩,⟨(R u96 Z1238 96),Z5133,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z5803,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2996,Z6668,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z500 74),Z4221,(R Z7558 u118 118),(R u74 Z500 74)⟩,⟨(R u96 Z1451 96),Z5305,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R (R Z5966 u68 68) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3167,(R Z6815 u68 68),Z3167,Z3167⟩⟩,⟨⟨Z742,Z4633,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5487,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z6143,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3425,(R Z7011 u118 118),Z3425,Z3425⟩⟩,⟨⟨Z992,Z4893,Z992,Z992⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨Z2676,Z6374,Z2676,Z2676⟩,⟨Z3641,Z7161,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3875,Z7462,(R Z297 u69 69)⟩,⟨Z1307,Z5171,Z1307,Z1307⟩,⟨(R Z2131 u73 73),Z5828,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3035,(R Z6722 u68 68),Z3035,Z3035⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4337,Z7609,(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1506 85),Z5357,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2328,(R Z6020 u68 68),Z2328,Z2328⟩,⟨(R u55 Z3228 55),(R (R Z6864 u68 68) u118 118),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4717,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5543,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),(R Z6238 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,(R Z7065 u75 75),Z3460,Z3460⟩⟩,⟨⟨(R Z1036 u68 68),Z4940,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1927,Z5723,Z1927,Z1927⟩,⟨(R u55 Z2807 55),Z6418,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3703,(R Z7311 u75 75),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z331,Z4005,Z7486,Z331⟩,⟨(R u74 Z1347 74),Z5225,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2183 u98 98),Z5852,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3056,(R Z6745 u68 68),Z3056,Z3056⟩⟩,⟨⟨Z633,Z4429,Z7770,Z633⟩,⟨(R u32 Z1535 32),Z5388,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6900,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z925,Z4769,Z925,Z925⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5569,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),(R Z6286 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3514,Z7088,Z3514,Z3514⟩⟩,⟨⟨(R Z1116 u21 21),Z5027,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5748,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2924 113),Z6574,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3771,(R Z7362 u75 75),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R Z7369 u75 75),(R u65 Z23 65)⟩,⟨(R u85 Z1127 85),Z5053,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1990,Z5760,Z1990,Z1990⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6584 u118 118),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z343,Z4029,Z7494,Z343⟩,⟨Z1377,Z5242,Z1377,Z1377⟩,⟨Z2204,Z5857,Z2204,Z2204⟩,⟨Z3086,(R (R Z6766 u68 68) u75 75),Z3086,Z3086⟩⟩,⟨⟨Z647,Z4465,Z7780,Z647⟩,⟨(R u96 Z1556 96),Z5396,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z6080,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,(R Z6929 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R Z932 u81 81),Z4779,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1798,Z5576,Z1798,Z1798⟩,⟨(R u113 Z2557 113),Z6295,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3538,Z7094,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R Z7396 u75 75),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z5077,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2029 u119 119),Z5785,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2985,Z6630,Z2985,Z2985⟩⟩,⟨⟨Z379,Z4172,Z7543,Z379⟩,⟨(R u32 Z1424 32),Z5281,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2241 u75 75),(R Z5891 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3141,(R Z6793 u68 68),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z703 74),Z4581,(R Z7824 u118 118),(R u74 Z703 74)⟩,⟨(R u96 Z1599 96),Z5417,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),Z6118,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,Z6962,Z3372,Z3372⟩⟩,⟨⟨Z979,Z4849,Z979,Z979⟩,⟨Z1826,Z5652,Z1826,Z1826⟩,⟨(R (R Z2651 u50 50) u51 51),Z6344,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3615,Z7145,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z286,Z3862,Z7420,Z286⟩,⟨(R u96 Z1247 96),Z5143,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z5811,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R Z6684 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z505 74),Z4241,Z7566,(R u74 Z505 74)⟩,⟨Z1466,Z5312,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z5994 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,(R Z6850 u68 68),Z3181,Z3181⟩⟩,⟨⟨(R Z771 u75 75),Z4673,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1645 96),Z5501,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R Z6150 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3434,(R Z7022 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z1010,Z4903,Z1010,Z1010⟩,⟨(R Z1893 u33 33),Z5698,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2748,(R Z6384 u118 118),Z2748,Z2748⟩,⟨Z3649,Z7170,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z304,Z3885,Z7468,Z304⟩,⟨(R (R Z1331 u10 10) u25 25),Z5188,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u34 Z2138 34),Z5833,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3044,(R Z6729 u68 68),Z3044,Z3044⟩⟩,⟨⟨Z590,Z4357,Z7616,Z590⟩,⟨(R u85 Z1512 85),Z5363,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2336,Z6030,Z2336,Z2336⟩,⟨Z3260,(R (R Z6875 u68 68) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z894,Z4732,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2481 112),(R Z6260 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,Z7073,Z3491,Z3491⟩⟩,⟨⟨(R Z1041 u68 68),Z4969,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u34 Z1936 34),Z5731,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2840,Z6428,Z2840,Z2840⟩,⟨Z3756,(R Z7317 u75 75),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3813,(R Z7376 u75 75),(R u65 Z67 65)⟩,⟨(R u55 Z1166 55),Z5060,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2004,Z5765,Z2004,Z2004⟩,⟨Z2946,Z6596,Z2946,Z2946⟩⟩,⟨⟨(R Z347 u69 69),Z4045,Z7499,(R Z347 u69 69)⟩,⟨Z1385,Z5255,Z1385,Z1385⟩,⟨Z2217,Z5861,Z2217,Z2217⟩,⟨Z3101,(R (R Z6777 u68 68) u75 75),Z3101,Z3101⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4505,(R Z7790 u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z5405,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6096,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,(R Z6941 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z941,Z4790,Z941,Z941⟩,⟨Z1809,Z5584,Z1809,Z1809⟩,⟨(R u113 Z2605 113),Z6316,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z7101,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3847,Z7403,(R u1 Z207 1)⟩,⟨(R u32 Z1218 32),Z5093,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z5792,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2989,Z6642,Z2989,Z2989⟩⟩,⟨⟨(R Z400 u68 68),Z4185,(R Z7547 u118 118),(R Z400 u68 68)⟩,⟨(R u32 Z1431 32),Z5291,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z5942,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),(R Z6800 u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z735,Z4609,Z735,Z735⟩,⟨(R u96 Z1603 96),Z5464,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),Z6136,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,Z6968,Z3385,Z3385⟩⟩,⟨⟨(R Z984 u81 81),Z4862,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1843,Z5669,Z1843,Z1843⟩,⟨Z2669,Z6350,Z2669,Z2669⟩,⟨Z3619,Z7150,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z290,Z3866,Z7454,Z290⟩,⟨(R u89 Z1287 89),Z5147,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5815,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6708,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4285,(R Z7600 u118 118),(R u74 (R Z509 u73 73) 74)⟩,⟨(R Z1490 u21 21),Z5335,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2312,(R Z6002 u68 68),Z2312,Z2312⟩,⟨Z3207,(R Z6856 u68 68),Z3207,Z3207⟩⟩,⟨⟨Z777,Z4693,Z777,Z777⟩,⟨(R u96 Z1649 96),Z5513,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),Z6160,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,(R Z7030 u118 118),Z3445,Z3445⟩⟩,⟨⟨Z1016,Z4912,Z1016,Z1016⟩,⟨Z1899,Z5706,Z1899,Z1899⟩,⟨(R (R Z2755 u50 50) u53 53),Z6396,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3663,(R Z7294 u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z314,Z3938,(R Z7474 u118 118),Z314⟩,⟨(R u89 Z1337 89),Z5198,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2159 u10 10),Z5837,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3048,(R Z6734 u68 68),Z3048,Z3048⟩⟩,⟨⟨Z620,Z4389,(R Z7624 u118 118),Z620⟩,⟨(R u32 Z1522 32),Z5374,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,Z6044,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6887,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4750,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5558,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2485 112),(R Z6268 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,(R Z7077 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5002,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨Z2866,Z6440,Z2866,Z2866⟩,⟨Z3761,(R Z7324 u75 75),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3820,(R (R Z7383 u75 75) u118 118),(R u65 Z130 65)⟩,⟨(R u85 Z1177 85),Z5064,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2016,Z5776,Z2016,Z2016⟩,⟨Z2965,Z6604,Z2965,Z2965⟩⟩,⟨⟨(R Z352 u69 69),Z4117,Z7533,(R Z352 u69 69)⟩,⟨(R u89 Z1399 89),Z5265,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2227,Z5865,Z2227,Z2227⟩,⟨Z3108,(R Z6784 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4536,Z7801,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5409,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R Z6108 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z6950,Z3331,Z3331⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4825,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1813,Z5603,Z1813,Z1813⟩,⟨(R Z2626 u119 119),Z6324,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3574,Z7106,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z251,Z3853,Z7408,Z251⟩,⟨(R u96 Z1232 96),Z5122,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z5798,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2993,Z6652,Z2993,Z2993⟩⟩,⟨⟨(R u74 Z497 74),Z4205,Z7554,(R u74 Z497 74)⟩,⟨(R u96 Z1445 96),Z5302,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z5956 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3163,(R Z6810 u68 68),Z3163,Z3163⟩⟩,⟨⟨Z739,Z4625,Z739,Z739⟩,⟨(R u96 Z1607 96),Z5479,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),Z6140,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,(R Z7004 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z989,Z4874,Z989,Z989⟩,⟨(R (R Z1866 u68 68) u98 98),Z5683,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2673,Z6368,Z2673,Z2673⟩,⟨Z3635,Z7156,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3870,Z7459,(R Z294 u69 69)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5161,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2110,Z5825,Z2110,Z2110⟩,⟨Z3028,(R (R Z6715 u68 68) u75 75),Z3028,Z3028⟩⟩,⟨⟨Z522,Z4309,Z7605,Z522⟩,⟨(R u85 Z1500 85),Z5339,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2316,(R (R Z6010 u68 68) u118 118),Z2316,Z2316⟩,⟨(R u55 Z3222 55),(R Z6861 u68 68),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4709,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5537,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),Z6168,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,(R Z7060 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z1024,Z4927,Z1024,Z1024⟩,⟨(R (R Z1923 u69 69) u117 117),Z5714,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 Z2795 55),Z6400,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3697,(R Z7301 u75 75),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3989,(R Z7480 u118 118),(R Z322 u3 3)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5213,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u74 Z2172 74),Z5848,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3052,(R Z6741 u68 68),Z3052,Z3052⟩⟩,⟨⟨Z627,Z4409,Z7631,Z627⟩,⟨(R u32 Z1532 32),Z5380,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6895,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z922,Z4759,Z922,Z922⟩,⟨Z1770,Z5563,Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R (R Z6276 u75 75) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3508,Z7082,Z3508,Z3508⟩⟩,⟨⟨Z1108,Z5016,Z1108,Z1108⟩,⟨(R (R Z1973 u98 98) u118 118),Z5745,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6448,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3765,(R Z7329 u75 75),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3824,(R (R Z7389 u75 75) u118 118),Z160⟩,⟨(R Z1199 u119 119),Z5069,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2025,Z5780,Z2025,Z2025⟩,⟨(R (R Z2971 u50 50) u57 57),Z6620,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z366,Z4137,Z7538,Z366⟩,⟨Z1413,Z5271,Z1413,Z1413⟩,⟨(R Z2237 u75 75),Z5869,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6788 u68 68) u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4553,Z7807,(R Z694 u10 10)⟩,⟨(R u32 Z1579 32),Z5413,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),Z6114,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R Z6954 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z969,Z4840,Z969,Z969⟩,⟨Z1818,Z5643,Z1818,Z1818⟩,⟨Z2647,(R Z6332 u118 118),Z2647,Z2647⟩,⟨Z3591,(R Z7140 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z263,Z3858,Z7415,Z263⟩,⟨(R u96 Z1241 96),Z5137,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z5805,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2997,Z6670,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z501 74),Z4229,(R Z7559 u118 118),(R u74 Z501 74)⟩,⟨(R u96 Z1452 96),Z5306,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R (R Z5968 u68 68) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3175,(R Z6816 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z743,Z4641,Z743,Z743⟩,⟨(R u32 Z1633 32),Z5489,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2433 112),Z6144,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3427,Z7014,Z3427,Z3427⟩⟩,⟨⟨Z993,Z4897,Z993,Z993⟩,⟨Z1873,Z5693,Z1873,Z1873⟩,⟨Z2677,Z6376,Z2677,Z2677⟩,⟨Z3642,Z7162,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3878,(R Z7463 u118 118),(R Z298 u69 69)⟩,⟨Z1322,Z5183,Z1322,Z1322⟩,⟨(R Z2133 u73 73),Z5829,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3037,(R Z6723 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4341,Z7610,(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5358,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2330,(R Z6022 u68 68),Z2330,Z2330⟩,⟨(R u55 Z3229 55),(R Z6866 u68 68),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4720,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5547,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),(R Z6239 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,(R Z7066 u75 75),Z3465,Z3465⟩⟩,⟨⟨Z1037,Z4942,Z1037,Z1037⟩,⟨(R u34 Z1930 34),Z5724,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6420,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3704,(R Z7312 u75 75),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z332,Z4009,Z7487,Z332⟩,⟨(R u74 Z1350 74),Z5227,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨Z3075,(R Z6746 u68 68),Z3075,Z3075⟩⟩,⟨⟨Z634,Z4433,(R Z7771 u118 118),Z634⟩,⟨(R u96 Z1546 96),Z5389,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z6072,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,(R Z6918 u75 75),Z3317,Z3317⟩⟩,⟨⟨Z926,Z4774,Z926,Z926⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5570,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2518 113),(R Z6288 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,Z7089,Z3527,Z3527⟩⟩,⟨⟨Z1121,Z5028,Z1121,Z1121⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u113 Z2927 113),Z6576,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3773,(R Z7363 u75 75),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38950 ok38950)
