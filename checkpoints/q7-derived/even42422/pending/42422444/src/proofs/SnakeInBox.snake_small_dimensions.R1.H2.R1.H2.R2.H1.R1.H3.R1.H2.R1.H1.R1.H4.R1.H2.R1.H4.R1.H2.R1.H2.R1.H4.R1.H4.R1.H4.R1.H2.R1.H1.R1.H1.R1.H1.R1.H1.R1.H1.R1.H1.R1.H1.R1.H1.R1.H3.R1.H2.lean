import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26376 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 89620801568798) (lf 141841429446666) (lf 141841429446666)) (node (lf 7583703081) (lf 981883680853770292) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 1071934784022020110) (lf 16174948553) (lf 16174948553)) (node (lf 2105599) (lf 15972810820) (lf 2105599) (lf 2105599))) (node (node (lf 113811198828687) (lf 981884785264377910) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622839) (lf 91270270189606) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 1071941381091704852) (lf 16980353243) (lf 16980353243)) (lf 3326245)) (node (node (lf 50031738740763) (lf 6862891440528599253016) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 74770146426888) (lf 1564857) (lf 1564857)) (node (lf 68726792478765) (lf 108861718052886) (lf 68726792478765) (lf 68726792478765)) (lf 3408225)) (node (node (lf 1315079681447600162) (lf 8043681221830785957916) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 59928551710733) (lf 1098955282677268492) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664461493) (lf 13288128548) (lf 139104664461493) (lf 139104664461493)) (lf 774708755769425936))) (node (node (node (lf 92919001391241) (lf 92369916182568) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378133375302656034) (lf 1319041) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16443482325) (lf 130851414065166) (lf 16443482325) (lf 16443482325)) (node (lf 3449251) (lf 16375513192) (lf 3449251) (lf 3449251))) (node (node (lf 114910844559497) (lf 981894680869027912) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124061) (lf 10805084210) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 851988) (lf 8523604047) (lf 8523604047)) (lf 3162419)) (node (node (lf 33537051025429) (lf 7379508360984463310872) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459208065542299714) (lf 9002758780282980319240) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 130307497500845) (lf 82470351962134) (lf 130307497500845) (lf 130307497500845)) (lf 3178861)) (node (node (lf 57728185999397) (lf 6715425577628246376478) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 135249326424076) (lf 1695823) (lf 1695823)) (node (lf 17047675062) (lf 129749620391972) (lf 17047675062) (lf 17047675062)) (lf 756694357796782104))) (node (node (node (lf 42333143932939) (lf 1135001675037114412) (lf 42333143932939) (lf 42333143932939)) (node (lf 34638307680295) (lf 10805690382) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 891790798524825614) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 1098987168514752562) (lf 3457297) (lf 3457297))) (node (node (lf 47830836387863) (lf 1135020366734786638) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 639585917232857096) (lf 16980091053) (lf 16980091053)) (node (lf 1056849) (lf 1062960569982205972) (lf 1056849) (lf 1056849)) (lf 3522881)) (node (node (lf 52228882915343) (lf 8855148809891132719132) (lf 52228882915343) (lf 52228882915343)) (node (lf 57730333745223) (lf 1071931485487251464) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773255855) (lf 10335322138) (lf 140203773255855) (lf 140203773255855)) (lf 3342709)) (node (node (lf 90673421238059478307602444) (lf 8855274911780210950174) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439695047) (lf 9529622542) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114554555) (lf 11140923430) (lf 17114554555) (lf 17114554555)) (lf 1144003925751349272))) (node (node (node (lf 774704907479523460) (lf 900818886352986164) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1107989974287310998) (lf 10805755926) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698504347) (lf 9076897040647423164430) (lf 14698504347) (lf 14698504347)) (node (lf 3522841) (lf 129749620686916) (lf 3522841) (lf 3522841))) (node (node (lf 84628054252200188107210772) (lf 6420151563962208682000) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325179) (lf 1107960283042840584) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 747680004066017302) (lf 16443613413) (lf 16443613413)) (lf 3293515)) (node (node (lf 270367) (lf 7379508363183486566428) (lf 270367) (lf 270367)) (node (lf 50032947060747) (lf 9076437672385918910476) (lf 50032947060747) (lf 50032947060747)) (node (lf 1153054011731837104) (lf 1062934181703090202) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3416479)) (node (node (lf 131403384938639) (lf 6862999537914772619308) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 7453160223793056235534) (lf 5436465225) (lf 5436465225)) (node (lf 9445872510601273245884) (lf 1071947978162110502) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 1080953531236483100)))) (node (node (node (node (lf 10872832132) (lf 1116982328389730334) (lf 10872832132) (lf 10872832132)) (node (lf 11879702673) (lf 8043699252721969889338) (lf 11879702673) (lf 11879702673)) (node (lf 14698586259) (lf 7305658328797149446158) (lf 14698586259) (lf 14698586259)) (node (lf 3162371) (lf 13288407110) (lf 3162371) (lf 3162371))) (node (node (lf 927837191354318991) (lf 1144014371850010678) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 1318980) (lf 12416524441) (lf 12416524441)) (node (lf 14832803997) (lf 3355738132) (lf 14832803997) (lf 14832803997)) (lf 3260711)) (node (node (lf 120407194837147) (lf 6420178589958019465240) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 74773770305544) (lf 1548473) (lf 1548473)) (node (lf 62129722466349) (lf 130851950936086) (lf 62129722466349) (lf 62129722466349)) (lf 3514795)) (node (node (lf 1324087979945549858) (lf 981870486714236956) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 130306155323595) (lf 7305658327697637818380) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117027413064843444) (lf 15972810788) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 837759150552727568))) (node (node (node (lf 756688309946753156) (lf 1134999476013858856) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 33538661834789) (lf 10805641224) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232641372183) (lf 891790796242960398) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 134156391448686) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 1144024267454660680) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 1098989370558283850) (lf 8389107765) (lf 8389107765)) (node (lf 14967070879) (lf 16509747220) (lf 14967070879) (lf 14967070879)) (lf 3326259)) (node (node (lf 85835946946058649289785356) (lf 9150395792063801491480) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 108860778528776) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080994217999302828) (lf 10335059994) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3309935)) (node (node (lf 97318121824393) (lf 7822230222052832739358) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028197556239) (lf 1098955282677383180) (lf 61028197556239) (lf 61028197556239)) (node (lf 113643749955258445145505848) (lf 1098987168514752548) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 819744752580083736))) (node (node (node (lf 42334217707533) (lf 837765199141748782) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258007) (lf 141296774184974) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368537) (lf 909805197034340366) (lf 14564368537) (lf 14564368537)) (node (lf 3195157) (lf 1071967769371164722) (lf 3195157) (lf 3195157))) (node (node (lf 1252047979033116695) (lf 131952334995542) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341807) (lf 8707502788712033533960) (lf 4228341807) (lf 4228341807)) (node (lf 1827025) (lf 134148204068884) (lf 1827025) (lf 1827025)) (lf 3227973)) (node (node (lf 86441664369572614550798350) (lf 6862945485923151052828) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99135754527527676485877768) (lf 8707754990291166740488) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139654017433774) (lf 129752707727386) (lf 139654017433774) (lf 139654017433774)) (lf 3309943)) (node (node (lf 129754989985965) (lf 8043681222930297585694) (lf 129754989985965) (lf 129754989985965)) (node (lf 122609439694991) (lf 909805195020632078) (lf 122609439694991) (lf 122609439694991)) (node (lf 16913219770) (lf 135251071254566) (lf 16913219770) (lf 16913219770)) (lf 774708756574732316))) (node (node (node (lf 918828892453707908) (lf 98966985949236) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655849) (lf 1062938032812687382) (lf 3825655849) (lf 3825655849)) (node (lf 6241869909) (lf 82467935666196) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 1107994367903989830) (lf 3473693) (lf 3473693))) (node (node (lf 828750302635278472) (lf 6862891436130552741904) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819226783) (lf 675614714251886600) (lf 12819226783) (lf 12819226783)) (node (lf 62129453998121) (lf 82470351699990) (lf 62129453998121) (lf 62129453998121)) (lf 3490125)) (node (node (lf 1319071) (lf 7379517370382741323804) (lf 1319071) (lf 1319071)) (node (lf 99740291233317385855918146) (lf 76969169551372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2007157) (lf 909811794104107034) (lf 2007157) (lf 2007157)) (lf 3539325)) (node (node (lf 1071953480082833550) (lf 8043618181331607306286) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7583965261) (lf 9002686725987477143566) (lf 7583965261) (lf 7583965261)) (node (lf 14093889002892771967038) (lf 557106) (lf 14093889002892771967038) (lf 14093889002892771967038)) (lf 756694358199435294)))) (node (node (node (node (lf 40133852274697) (lf 783718705078321192) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686381) (lf 9150566947541339553850) (lf 16174686381) (lf 16174686381)) (node (lf 14631469202) (lf 9002758783581515202574) (lf 14631469202) (lf 14631469202)) (node (lf 3227907) (lf 135253218738246) (lf 3227907) (lf 3227907))) (node (node (lf 82209907429036952849072140) (lf 981886984287633466) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11584834534455804051482) (lf 13557309514) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9298154428528259072156) (lf 129749620129812) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3375405)) (node (node (lf 120409073901723) (lf 7600770210677578252312) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 91268592222216) (lf 1515697) (lf 1515697)) (node (lf 139104396091621) (lf 891795194289471510) (lf 139104396091621) (lf 139104396091621)) (lf 3228003)) (node (node (lf 100066833784994) (lf 9371927859933582409756) (lf 100066833784994) (lf 100066833784994)) (node (lf 130306155323533) (lf 9395650572) (lf 130306155323533) (lf 130306155323533)) (node (lf 69827109511223) (lf 108856349179940) (lf 69827109511223) (lf 69827109511223)) (lf 89619862044688))) (node (node (node (lf 1006739467) (lf 819749701120606252) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299813) (lf 747674512614801420) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104419557713690646) (lf 1071934784022134798) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3244301) (lf 111055641018418) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 981896879892283468) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107381) (lf 76974940848136) (lf 12685107381) (lf 12685107381)) (node (lf 1144036915530023070) (lf 6979731476) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3506491)) (node (node (lf 990895282853224602) (lf 6346391615862070296604) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13826064583) (lf 130851011411976) (lf 13826064583) (lf 13826064583)) (node (lf 69826572574799) (lf 1062934181702828058) (lf 69826572574799) (lf 69826572574799)) (lf 3441009)) (node (node (lf 96768366002312) (lf 6863008537417445982238) (lf 96768366002312) (lf 96768366002312)) (node (lf 100948774286038799349235726) (lf 1062926485121990668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641107641) (lf 134148204068900) (lf 136905641107641) (lf 136905641107641)) (lf 918823944382414872))) (node (node (node (lf 9887797121270329483274) (lf 95668451065902) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 93696104730989123407855638) (lf 1071934785297694734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1071934784022577166) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 130849266532402) (lf 3211543) (lf 3211543))) (node (node (lf 86871620378770) (lf 1080983768276009050) (lf 86871620378770) (lf 86871620378770)) (node (lf 4228309023) (lf 747672307484491784) (lf 4228309023) (lf 4228309023)) (node (lf 1810593) (lf 6125012669280108625942) (lf 1810593) (lf 1810593)) (lf 3162439)) (node (node (lf 105014032031887) (lf 7527046286976412385308) (lf 105014032031887) (lf 105014032031887)) (node (lf 114362699792520) (lf 1071931485487693832) (lf 114362699792520) (lf 114362699792520)) (node (lf 111225898279995991998988336) (lf 84666959151130) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3449251)) (node (node (lf 1433647) (lf 981871586225864734) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1098956382188765198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 14020102025498824900668) (lf 1098969576328544294) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 837759151358033948))) (node (node (node (lf 43432789811215) (lf 1135006073083625524) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 88521021358106) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 1098960780235292692) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 9076870052035007725642) (lf 3440927) (lf 3440927))) (node (node (lf 1269787) (lf 6862900443329807499280) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 675614717875765256) (lf 516145) (lf 516145)) (node (lf 1621361843598065704) (lf 91269531746326) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391829)) (node (node (lf 1335331) (lf 7600896313666168111132) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 82472767504396) (lf 120410416455883) (lf 120410416455883)) (node (lf 1675407239156768820) (lf 11140382756) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3441023)) (node (node (lf 3288719405) (lf 7600896326860307644468) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 7453178238191565750286) (lf 7583965201) (lf 7583965201)) (node (lf 17114783935) (lf 15838576690) (lf 17114783935) (lf 17114783935)) (lf 810734798842003486)))) (node (node (node (node (lf 1188989886728896521) (lf 900812295390167080) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8855234388183685070992) (lf 9298077857433082495048) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51132995510293) (lf 108861181181966) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293443) (lf 134153975529546) (lf 3293443) (lf 3293443))) (node (node (lf 97316511015053) (lf 918844286085726280) (lf 97316511015053) (lf 97316511015053)) (node (lf 104466222637210) (lf 15972810785) (lf 104466222637210) (lf 104466222637210)) (node (lf 6376087583) (lf 409620) (lf 6376087583) (lf 6376087583)) (lf 3522861)) (node (node (lf 981886983818403986) (lf 7379472332187444281368) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 565315) (lf 7453232278088559411208) (lf 565315) (lf 565315)) (node (lf 139104396091565) (lf 1071939182068645910) (lf 139104396091565) (lf 139104396091565)) (lf 3178857)) (node (node (lf 57727112241189) (lf 6862963501421172195358) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062963875027697804) (lf 9396092940) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1684415537855774774) (lf 130849266090020) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1134996725959720976))) (node (node (node (lf 5033287691) (lf 927836092177694764) (lf 5033287691) (lf 5033287691)) (node (lf 16376070325) (lf 725162012908371982) (lf 16376070325) (lf 16376070325)) (node (lf 8120901719) (lf 1062927584633323534) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 135247849619506) (lf 3293455) (lf 3293455))) (node (node (lf 1243039680132481045) (lf 1144026466477916236) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685058221) (lf 639585915219591176) (lf 12685058221) (lf 12685058221)) (node (lf 778273) (lf 909835981346619412) (lf 778273) (lf 778273)) (lf 3408193)) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535120453701) (lf 891787497708077064) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143666798638) (lf 747682203894595610) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539313)) (node (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 675618010907705358) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153058410180837560) (lf 11140481062) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 981874339165716504))) (node (node (node (lf 112710479126669) (lf 1144009973803499566) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802505322663) (lf 10805084180) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827035) (lf 9003074035555431710734) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 1108016358136594482) (lf 3408153) (lf 3408153))) (node (node (lf 1253401) (lf 1135043456478969976) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 909801896485748744) (lf 8523341855) (lf 8523341855)) (node (lf 9445732885817342951584) (lf 693636812966674454) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663)) (node (node (lf 8191210140627843104918) (lf 6862972507520915324956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 639588117464072204) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 1062934181702942746) (lf 132507192107185) (lf 132507192107185)) (lf 3187075)) (node (node (lf 91277957943850287122137102) (lf 9371927861033094037534) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 82472901722126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549869) (lf 1107976775717650470) (lf 16980549869) (lf 16980549869)) (lf 927831143905607708))) (node (node (node (lf 9961593097067841052682) (lf 918834390481076278) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639513) (lf 10805084196) (lf 8120639513) (lf 8120639513)) (node (lf 6241755165) (lf 891797393312530452) (lf 6241755165) (lf 6241755165)) (lf 3178789)) (node (node (lf 32437539397643) (lf 8043618164838932889616) (lf 32437539397643) (lf 32437539397643)) (node (lf 1056825) (lf 84671522357256) (lf 1056825) (lf 1056825)) (node (lf 1941613) (lf 8781397859094644441110) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 1368227) (lf 8855274910680699322396) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 9395535884) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 1071947978161569828) (lf 139104933028021) (lf 139104933028021)) (lf 734170311808974864)) (node (node (lf 3288703017) (lf 7822347327737772490804) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 78069889269774) (lf 14027448465) (lf 14027448465)) (node (lf 1056895) (lf 13288128580) (lf 1056895) (lf 1056895)) (lf 900809546275553310))))) (node (node (node (node (node (lf 1204357) (lf 981874339568369694) (lf 1204357) (lf 1204357)) (node (lf 7583703057) (lf 1116991671688151092) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 1098956382188896270) (lf 14027399313) (lf 14027399313)) (node (lf 2105597) (lf 16375513156) (lf 2105597) (lf 2105597))) (node (node (lf 95668115996815) (lf 1080963977066709046) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416622761) (lf 409633) (lf 12416622761) (lf 12416622761)) (node (lf 14832853149) (lf 1098962979258581012) (lf 14832853149) (lf 14832853149)) (lf 3162407)) (node (node (lf 50031738707979) (lf 7379400274593406222360) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564849) (lf 74771354386440) (lf 1564849) (lf 1564849)) (node (lf 59930564993069) (lf 111060741341206) (lf 59930564993069) (lf 59930564993069)) (lf 3440993)) (node (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1107962482066227212) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664330421) (lf 13556596772) (lf 139104664330421) (lf 139104664330421)) (lf 783715955024183312))) (node (node (node (lf 110511187435657) (lf 981877088682983464) (lf 110511187435657) (lf 110511187435657)) (node (lf 1378133375436873762) (lf 725162012505718792) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 134155184308437) (lf 134149948997646) (lf 134155184308437) (lf 134155184308437)) (node (lf 3482023) (lf 16509747304) (lf 3482023) (lf 3482023))) (node (node (lf 7674638256168252850316) (lf 1080973872671359048) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107771) (lf 111061479538756) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 15838576660) (lf 8523603999) (lf 8523603999)) (lf 3195187)) (node (node (lf 51129237069845) (lf 7600869289869380583448) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459212463588810818) (lf 9076545756577952743432) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104127393965) (lf 891795196571336726) (lf 139104127393965) (lf 139104127393965)) (lf 3244397)) (node (node (lf 57727112224777) (lf 6862999530218191224862) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 909804095509250060) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 134148203773988) (lf 2039929) (lf 2039929)) (lf 774708756306296856))) (node (node (node (lf 42334217674763) (lf 1144008874291871788) (lf 42334217674763) (lf 42334217674763)) (node (lf 65425170161715) (lf 9530515470) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901657) (lf 8781541969884674048014) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 1107994367903711282) (lf 3490065) (lf 3490065))) (node (node (lf 47832447000599) (lf 1144027565989544014) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 639585918440816648) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 1071967769371164692) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567)) (node (node (lf 52231030431771) (lf 9150296715071022415900) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259986953) (lf 1098953083654127624) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654084813006) (lf 108861986488346) (lf 139654084813006) (lf 139654084813006)) (lf 3211639)) (node (node (lf 130304007577741) (lf 9150422816960100646942) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717255) (lf 78068681179150) (lf 131405532717255) (lf 131405532717255)) (node (lf 17047716058) (lf 129753513033766) (lf 17047716058) (lf 17047716058)) (lf 734173611149213724))) (node (node (node (lf 918820095555379332) (lf 918833290969448500) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107986675685179542) (lf 88520752922646) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794203) (lf 747680004065902612) (lf 1794203) (lf 1794203)) (node (lf 3244315) (lf 134148204068932) (lf 3244315) (lf 3244315))) (node (node (lf 84628054252200188107210760) (lf 7379382255796850196496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 675614713312362504) (lf 12819292335) (lf 12819292335)) (node (lf 16376496357) (lf 10066624534) (lf 16376496357) (lf 16376496357)) (lf 3342667)) (node (node (lf 270365) (lf 810733700605444124) (lf 270365) (lf 270365)) (node (lf 58829040082955) (lf 693631310173995020) (lf 58829040082955) (lf 58829040082955)) (node (lf 9445818464107209818288) (lf 1098962979258925082) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3441021)) (node (node (lf 131404458745999) (lf 8043618180232095678508) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 675618016410648590) (lf 7583965263) (lf 7583965263)) (node (lf 2089087) (lf 1107976775717945382) (lf 2089087) (lf 2089087)) (lf 1116982328255512604)))) (node (node (node (node (lf 9463472261) (lf 1134996726899245086) (lf 9463472261) (lf 9463472261)) (node (lf 16174686383) (lf 8043708259921224646714) (lf 16174686383) (lf 16174686383)) (node (lf 1786068) (lf 7453232281387094294542) (lf 1786068) (lf 1786068)) (node (lf 3187075) (lf 129755660517446) (lf 3187075) (lf 3187075))) (node (node (lf 113261375897743) (lf 900822190994817082) (lf 113261375897743) (lf 113261375897743)) (node (lf 16711622825) (lf 13288128545) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 4563697684) (lf 16980353229) (lf 16980353229)) (lf 3309863)) (node (node (lf 120407060603027) (lf 6641539518842936737816) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548465) (lf 1071931485487136776) (lf 1548465) (lf 1548465)) (node (lf 68726792233005) (lf 134150485868566) (lf 68726792233005) (lf 68726792233005)) (lf 3539297)) (node (node (lf 1324087980348203042) (lf 8855419025868775440412) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912724082829) (lf 747674510937079820) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135041811574325428) (lf 16375513124) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 900809545336029200))) (node (node (node (lf 900803498022609028) (lf 1144006675268616232) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 29140480991253) (lf 88519813398536) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 909805195020877838) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529))) (node (node (lf 1237139) (lf 927853684363739212) (lf 1237139) (lf 1237139)) (node (lf 4094009373) (lf 135247849914401) (lf 4094009373) (lf 4094009373)) (node (lf 17114587343) (lf 4563812372) (lf 17114587343) (lf 17114587343)) (lf 3359031)) (node (node (lf 85837127663781805736280076) (lf 7379535382582227583000) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468216364308684866) (lf 111059801817096) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1135037413527748780) (lf 84665751076890) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342703)) (node (node (lf 101716168335497) (lf 810734800117071902) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197523471) (lf 1107962482066341900) (lf 61028197523471) (lf 61028197523471)) (node (lf 113643749955257345633878072) (lf 1098989367538040868) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 837759151089598488))) (node (node (node (lf 42334217805837) (lf 900815593925050414) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 1062927584633036814) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885001) (lf 9002920913168100835342) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 1098989367538040882) (lf 3277077) (lf 3277077))) (node (node (lf 100615985504407) (lf 136350381572182) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 675614712372822024) (lf 4228341791) (lf 4228341791)) (node (lf 1826977) (lf 135247849914388) (lf 1826977) (lf 1826977)) (lf 3260741)) (node (node (lf 86441664369572614550765582) (lf 7379454319987958022172) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119310502125705) (lf 8781541966586139164680) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974385) (lf 130852219371546) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 129754184654988) (lf 8043699237328807100446) (lf 129754184654988) (lf 129754184654988)) (node (lf 131405532717199) (lf 78072305057806) (lf 131405532717199) (lf 131405532717199)) (node (lf 17047437498) (lf 891803990382493734) (lf 17047437498) (lf 17047437498)) (lf 783715955829489692))) (node (node (node (lf 1171471) (lf 1080962877555081268) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 1071945232067444758) (lf 3825655833) (lf 3825655833)) (node (lf 6241869901) (lf 891795194289242132) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 9076870049835984470086) (lf 3490077) (lf 3490077))) (node (node (lf 972878685320454294) (lf 7379400270195359711248) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325167) (lf 675614715459846152) (lf 17114325167) (lf 17114325167)) (node (lf 66527500509225) (lf 1071939182068531222) (lf 66527500509225) (lf 66527500509225)) (lf 3539277)) (node (node (lf 1319069) (lf 8043600157037493141532) (lf 1319069) (lf 1319069)) (node (lf 99740291179273090748661770) (lf 76972793430028) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867093) (lf 1062934181703385114) (lf 68727597867093) (lf 68727597867093)) (lf 3359103)) (node (node (lf 1071961176731410574) (lf 7822239241346715402292) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448785) (lf 9076473702282449567758) (lf 5436448785) (lf 5436448785)) (node (lf 115457138711701987074490430) (lf 13288128562) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 774708756708950046)))) (node (node (node (node (lf 40134926016521) (lf 810740302842593320) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879653521) (lf 9298140900131284402234) (lf 11879653521) (lf 11879653521)) (node (lf 1786002) (lf 9076545759876487626766) (lf 1786002) (lf 1786002)) (node (lf 3252619) (lf 13556842570) (lf 3252619) (lf 3252619))) (node (node (lf 82209907429036952849072136) (lf 1116994973108994106) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1414164371881811994) (lf 852001) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1826911) (lf 11140382740) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 837756402579759250) (lf 8043492068447412797464) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515681) (lf 747672308289945608) (lf 1515681) (lf 1515681)) (node (lf 132507057823949) (lf 909809593067388950) (lf 132507057823949) (lf 132507057823949)) (lf 3260771)) (node (node (lf 100067236438178) (lf 6641584558137745408030) (lf 100067236438178) (lf 100067236438178)) (node (lf 130306960629901) (lf 9395798028) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528440148023) (lf 111055640870948) (lf 66528440148023) (lf 66528440148023)) (lf 981874338628845584))) (node (node (node (lf 1812045835) (lf 837764099630121004) (lf 1812045835) (lf 1812045835)) (node (lf 64324987297813) (lf 9395511308) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 1098956382189010958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293453) (lf 6979878962) (lf 3293453) (lf 3293453))) (node (node (lf 46732801155093) (lf 1080976071694614604) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 630578717978099720) (lf 12685107373) (lf 12685107373)) (node (lf 778333) (lf 129749620244500) (lf 778333) (lf 778333)) (lf 3522875)) (node (node (lf 8117414157133615939724) (lf 6641539521041959993372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1638599) (lf 134149546344456) (lf 1638599) (lf 1638599)) (node (lf 69826572574767) (lf 1071941381091786778) (lf 69826572574767) (lf 69826572574767)) (lf 3457393)) (node (node (lf 101166412513416) (lf 8043600158137004769310) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 1107962482066784268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153058410315284696) (lf 135247849914404) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 927831143637172248))) (node (node (node (lf 9887797121271134789642) (lf 1080959579020197934) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 135802102669479) (lf 270356) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154291458074) (lf 1098956382189453326) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3227927) (lf 134148204068914) (lf 3227927) (lf 3227927))) (node (node (lf 100065759912082) (lf 1117024659922944112) (lf 100065759912082) (lf 100065759912082)) (node (lf 8523341879) (lf 9126969352) (lf 8523341879) (lf 8523341879)) (node (lf 1777873) (lf 84672461881366) (lf 1777873) (lf 1777873)) (lf 3211591)) (node (node (lf 122606218076303) (lf 7822194192156302082076) (lf 122606218076303) (lf 122606218076303)) (node (lf 118760746303624) (lf 1107960283043528712) (lf 118760746303624) (lf 118760746303624)) (node (lf 111225898279995991730552880) (lf 891797393312727066) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3473785)) (node (node (lf 26941189316623) (lf 8855419026968287068190) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1107963581577723918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 14020102025498824769596) (lf 91266444984358) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 837755297094647836))) (node (node (node (lf 43433863553039) (lf 1144013272338382900) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 1071945232335880218) (lf 8120639541) (lf 8120639541)) (node (lf 8389369941) (lf 1107967979624251412) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 1108015258624950376) (lf 3473695) (lf 3473695))) (node (node (lf 17044376608779) (lf 7379409277394614468624) (lf 17044376608779) (lf 17044376608779)) (node (lf 499769) (lf 8781325793804024987656) (lf 499769) (lf 499769)) (node (lf 7449976939) (lf 747680004871340054) (lf 7449976939) (lf 7449976939)) (lf 3539285)) (node (node (lf 303139) (lf 7822257242551085383708) (lf 303139) (lf 303139)) (node (lf 13826097355) (lf 675616913275142156) (lf 13826097355) (lf 13826097355)) (node (lf 1675405039931916340) (lf 91262820859940) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3473791)) (node (node (lf 3288719401) (lf 837768492509249588) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 693632414920163342) (lf 14027448525) (lf 14027448525)) (node (lf 17114718399) (lf 15972810802) (lf 17114718399) (lf 17114718399)) (lf 819744752982736926)))) (node (node (node (node (lf 1188989886728962057) (lf 918826693899681832) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 88520082333708) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 111060204470286) (lf 64327135043605) (lf 64327135043605)) (node (lf 3318163) (lf 135253487173706) (lf 3318163) (lf 3318163))) (node (node (lf 114908697059469) (lf 927851485340483656) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548349) (lf 15973228654) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 557076) (lf 6376054863) (lf 6376054863)) (lf 3359023)) (node (node (lf 981886983952621714) (lf 7600842268271616311320) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 581699) (lf 747672311913824264) (lf 581699) (lf 581699)) (node (lf 132507057627309) (lf 1098960780235522070) (lf 132507057627309) (lf 132507057627309)) (lf 3211625)) (node (node (lf 57727112241161) (lf 8043555122140730982430) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 129751768203276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140204444672183) (lf 134148203626532) (lf 140204444672183) (lf 140204444672183)) (lf 1144003925214478352))) (node (node (node (lf 5033385995) (lf 94568939438124) (lf 5033385995) (lf 5033385995)) (node (lf 16376103093) (lf 88520215789582) (lf 16376103093) (lf 16376103093)) (node (lf 5973401625) (lf 1071934784022282254) (lf 5973401625) (lf 5973401625)) (node (lf 3375377) (lf 909835981346619442) (lf 3375377) (lf 3375377))) (node (node (lf 1243039680132513813) (lf 113260637110350) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685058205) (lf 5534662808028219293704) (lf 12685058205) (lf 12685058205)) (node (lf 761945) (lf 1062958370958917652) (lf 761945) (lf 761945)) (lf 3440961)) (node (node (lf 34636696870935) (lf 7822131141761518780444) (lf 34636696870935) (lf 34636696870935)) (node (lf 48933166964805) (lf 909801896485994504) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203907735759) (lf 747682205102555162) (lf 140203907735759) (lf 140203907735759)) (lf 3178869)) (node (node (lf 59926403915789) (lf 7822257243650597011486) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 693632409685622798) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114833115) (lf 11140628518) (lf 17114833115) (lf 17114833115)) (lf 1080953530968047640))) (node (node (node (lf 112711552868493) (lf 819754099167117364) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968320663) (lf 111061479538708) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070923) (lf 9076861011850404134926) (lf 14967070923) (lf 14967070923)) (node (lf 3424537) (lf 1108019656671526962) (lf 3424537) (lf 3424537))) (node (node (lf 13745439023113) (lf 1144050655733727352) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 74773770174472) (lf 12819325111) (lf 12819325111)) (node (lf 194620672196642) (lf 8707556839604143472662) (lf 194620672196642) (lf 194620672196642)) (lf 3424585)) (node (node (lf 8191210140627843104910) (lf 7379481341585722294300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 50033081294923) (lf 639588119879991308) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507191877809) (lf 1098962979258777626) (lf 132507191877809) (lf 132507191877809)) (lf 3219847)) (node (node (lf 131403519221927) (lf 7379508369780556333096) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 675618012786769934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549821) (lf 8707755006783841157158) (lf 16980549821) (lf 16980549821)) (lf 954852741669879836))) (node (node (node (lf 9961593105864873598986) (lf 927841589735833654) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639157) (lf 11140382753) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 909811792090447892) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 50029725442059) (lf 900799096083251216) (lf 50029725442059) (lf 50029725442059)) (node (lf 401441) (lf 693629113969360904) (lf 401441) (lf 401441)) (node (lf 68727060930667) (lf 9076545764274534137878) (lf 68727060930667) (lf 68727060930667)) (lf 3391835)) (node (node (lf 29140078370853) (lf 9150422815860589019164) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458688581) (lf 76969169682444) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905641205973) (lf 1107976775717404708) (lf 136905641205973) (lf 136905641205973)) (lf 734172510832263184)) (node (node (lf 3288702993) (lf 927840485056823348) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 909805195020763150) (lf 14027432137) (lf 14027432137)) (node (lf 1056893) (lf 13556596804) (lf 1056893) (lf 1056893)) (lf 918823944785068062))))) (node (node (node (node (node (lf 1335429) (lf 981871586225709086) (lf 1335429) (lf 1335429)) (node (lf 11879702701) (lf 8043618185729653817398) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 1107963581577854990) (lf 16174948497) (lf 16174948497)) (node (lf 2105593) (lf 16509747268) (lf 2105593) (lf 2105593))) (node (node (lf 113260302041231) (lf 1116992774085738550) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416622745) (lf 1318962) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 91262015537172) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 10404368998033204142090) (lf 7526974227183351070744) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564833) (lf 891787497707962376) (lf 1564833) (lf 1564833)) (node (lf 68727060930637) (lf 10067181590) (lf 68727060930637) (lf 68727060930637)) (lf 3473761)) (node (node (lf 30239724216359) (lf 8043708243428550230044) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 91268860657676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135043461982748884) (lf 852004) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 810737552788455440))) (node (node (node (lf 110512261177481) (lf 1080956280485314600) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 88519813136392) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 135249460641806) (lf 65426915254343) (lf 65426915254343)) (node (lf 3514795) (lf 130857722298476) (lf 3514795) (lf 3514795))) (node (node (lf 7674638256168252850312) (lf 1117002669690388552) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074925) (lf 129749620391969) (lf 4094074925) (lf 4094074925)) (node (lf 14967070927) (lf 15972810772) (lf 14967070927) (lf 14967070927)) (lf 3277107)) (node (node (lf 33537051025421) (lf 7822230218754297856024) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463857246274) (lf 9127215112) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1135039063399366860) (lf 909809595080851478) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3244399)) (node (node (lf 89464347826477860678582280) (lf 7379508364282998194206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435743043599) (lf 76972793675788) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 108858631045156) (lf 66528440393833) (lf 66528440393833)) (lf 783715955561054232))) (node (node (node (lf 24740957921293) (lf 810743601377476654) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 88520215904270) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 9002902898769591320590) (lf 14564368585) (lf 14564368585)) (node (lf 3522833) (lf 111057654333490) (lf 3522833) (lf 3522833))) (node (node (lf 47832447049751) (lf 116559171993684) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 7305550239107557474312) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 129749620686868) (lf 1827037) (lf 1827037)) (lf 3178821)) (node (node (lf 86440483642843358226989070) (lf 9297870667660967264284) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 57729796874309) (lf 74773770567688) (lf 57729796874309) (lf 57729796874309)) (node (lf 139654084812974) (lf 111061009776666) (lf 139654084812974) (lf 139654084812974)) (lf 3252619)) (node (node (lf 130304812884109) (lf 9297996769550045495326) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 78069889138702) (lf 113813078204559) (lf 113813078204559)) (node (lf 17047716026) (lf 130853024677926) (lf 17047716026) (lf 17047716026)) (lf 711654507528044572))) (node (node (node (lf 918828891648401540) (lf 927840490224205876) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974220062870) (lf 88520753217558) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698504347) (lf 10066509844) (lf 14698504347) (lf 14698504347)) (node (lf 3391773) (lf 1071965570348154950) (lf 3391773) (lf 3391773))) (node (node (lf 84628054252200188107194376) (lf 7600743184681767469072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 6124994647185017716744) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642313) (lf 82466727821334) (lf 66528037642313) (lf 66528037642313)) (lf 3391821)) (node (node (lf 270361) (lf 8043591149838238384156) (lf 270361) (lf 270361)) (node (lf 50033081278475) (lf 76968230027276) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153054011731607728) (lf 891797395594592282) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3473789)) (node (node (lf 855780697969049742) (lf 7527172396562072010796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 8707538820807587446798) (lf 5436465169) (lf 5436465169)) (node (lf 14093889002893308969054) (lf 9003083055948826001446) (lf 14093889002893308969054) (lf 14093889002893308969054)) (lf 1134996726765027356)))) (node (node (node (node (lf 1122313) (lf 1144003926154002462) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 8043735281518988918842) (lf 11879686313) (lf 11879686313)) (node (lf 14631469202) (lf 747675610448707598) (lf 14631469202) (lf 14631469202)) (node (lf 3195139) (lf 130855172161606) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 927843788759089210) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 13288874054) (lf 16711622809) (lf 16711622809)) (node (lf 14832738461) (lf 108856349065236) (lf 14832738461) (lf 14832738461)) (lf 3326247)) (node (node (lf 120409073885339) (lf 6862900447727854010392) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 1098953083654012936) (lf 1548449) (lf 1548449)) (node (lf 13429788193594314408012) (lf 135249997512726) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3162467)) (node (node (lf 100617059377319) (lf 9150566931048665137180) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849485) (lf 8707610877302113878028) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 16509747236) (lf 2023543) (lf 2023543)) (lf 918823943845543952))) (node (node (node (lf 900812294115631236) (lf 783720904101576748) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987412517) (lf 76974471151628) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996333166656798742) (lf 78072305303566) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3326217) (lf 135256305746036) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 954875282128011340) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 630578717038575624) (lf 8389107757) (lf 8389107757)) (node (lf 14966972575) (lf 108856349179924) (lf 14966972575) (lf 14966972575)) (lf 3359035)) (node (node (lf 85837127663781805736230924) (lf 8043618169236979400728) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762355195970) (lf 9127657480) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1957999) (lf 909811792090529818) (lf 1957999) (lf 1957999)) (lf 3375473)) (node (node (lf 828759099802173576) (lf 8043591150937750011934) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 61029271330831) (lf 909804095509397516) (lf 61029271330831) (lf 61029271330831)) (node (lf 136905775554745) (lf 129749620686884) (lf 136905775554745) (lf 136905775554745)) (lf 900809545872900120))) (node (node (node (lf 9887652997286160605194) (lf 918829992434565166) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 65424633159703) (lf 1062938032275816462) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564270233) (lf 9076707889463073259534) (lf 14564270233) (lf 14564270233)) (node (lf 3293461) (lf 1107996566926999602) (lf 3293461) (lf 3293461))) (node (node (lf 100615985488019) (lf 138549404860502) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 693629111150739464) (lf 8523341883) (lf 8523341883)) (node (lf 1810649) (lf 1099008059235991572) (lf 1810649) (lf 1810649)) (lf 3293509)) (node (node (lf 87421577519247) (lf 8043537106642709839900) (lf 87421577519247) (lf 87421577519247)) (node (lf 118761216090310) (lf 909801898499457032) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129856946281) (lf 134150754304026) (lf 62129856946281) (lf 62129856946281)) (lf 3408249)) (node (node (lf 129754989961356) (lf 8043708244528061857822) (lf 129754989961356) (lf 129754989961356)) (node (lf 122609439662223) (lf 1062927584632930318) (lf 122609439662223) (lf 122609439662223)) (node (lf 2072701) (lf 91266444836902) (lf 2072701) (lf 2072701)) (lf 810737553593761820))) (node (node (node (lf 17043571204107) (lf 1080962874132160564) (lf 17043571204107) (lf 17043571204107)) (node (lf 8120639543) (lf 10335035418) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 909809593067159572) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 1071967769371410506) (lf 3359007) (lf 3359007))) (node (node (lf 7969822190145161576584) (lf 7822122127965194256400) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 7305586267904576503816) (lf 17114325151) (lf 17114325151)) (node (lf 1621361844068098088) (lf 1098960780235407382) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359055)) (node (node (lf 1319065) (lf 7379535384781250838556) (lf 1319065) (lf 1319065)) (node (lf 99740291233316286277107722) (lf 1098955282677137420) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867061) (lf 1071941381092343834) (lf 68727597867061) (lf 68727597867061)) (lf 3383707)) (node (node (lf 1071961176664227982) (lf 819754093999734836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 693632410356760590) (lf 7583965257) (lf 7583965257)) (node (lf 17114783983) (lf 13556596786) (lf 17114783983) (lf 17114783983)) (lf 783715955963707422)))) (node (node (node (node (lf 40134926082057) (lf 819747502097350696) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686377) (lf 9371927876426256826426) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 9529868302) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 129755928952906) (lf 3260675) (lf 3260675))) (node (node (lf 82209907429036952849055752) (lf 1135009371618508858) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107355) (lf 1319016) (lf 12685107355) (lf 12685107355)) (node (lf 6376087639) (lf 91266444738580) (lf 6376087639) (lf 6376087639)) (lf 3457325)) (node (node (lf 981871590655615122) (lf 6641584554839210524696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1450145) (lf 747672309497905160) (lf 1450145) (lf 1450145)) (node (lf 132507057823917) (lf 82470351814678) (lf 132507057823917) (lf 132507057823917)) (lf 3309923)) (node (node (lf 1384489) (lf 6862945487022662680606) (lf 1384489) (lf 1384489)) (node (lf 1062970472298815690) (lf 108861046964236) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826975031351) (lf 6979731492) (lf 69826975031351) (lf 69826975031351)) (lf 1080953530431176720))) (node (node (node (lf 5033271307) (lf 900814494413422636) (lf 5033271307) (lf 5033271307)) (node (lf 12617973941) (lf 10805673996) (lf 12617973941) (lf 12617973941)) (node (lf 1777753) (lf 909805195021025294) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 129749620391986) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 1117004868713644108) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 630578721601978376) (lf 12685107357) (lf 12685107357)) (node (lf 778321) (lf 135247849472020) (lf 778321) (lf 778321)) (lf 3350935)) (node (node (lf 990895282853224588) (lf 6862900449926877265948) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1687751) (lf 135249057988616) (lf 1687751) (lf 1687751)) (node (lf 62129856700463) (lf 1098962979258662938) (lf 62129856700463) (lf 62129856700463)) (lf 3482023)) (node (node (lf 828759099802173576) (lf 7379535385880762466334) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 100949364644900102929432590) (lf 8781713105571002810380) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445854497302812229816) (lf 1099008059235991588) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 954852741401444376))) (node (node (node (lf 112709673787525) (lf 1080959575597277230) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669463) (lf 1318932) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955624935450) (lf 1107963581578412046) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 135247849914418) (lf 3277079) (lf 3277079))) (node (node (lf 100066162573463) (lf 1135039058432458864) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228243487) (lf 74770146295816) (lf 4228243487) (lf 4228243487)) (node (lf 1777825) (lf 693636809342795798) (lf 1777825) (lf 1777825)) (lf 3260743)) (node (node (lf 7010483411371519295630) (lf 8043555121041219354652) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 972891882211819656) (lf 9003083039456151584776) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 111225898279994892218925104) (lf 909811792090644506) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3506553)) (node (node (lf 61026049777679) (lf 9150566932148176764958) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781587041621250719886) (lf 675618011847245838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 14020102025498287898684) (lf 1062940778772856870) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 900809546141335580))) (node (node (node (lf 25840603750411) (lf 837769597188259894) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825541145) (lf 294945) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 10334978068) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 1099009158747635816) (lf 3490079) (lf 3490079))) (node (node (lf 32437673631771) (lf 8043492064049366286352) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 9002686722688942260232) (lf 499761) (lf 499761)) (node (lf 7315742795) (lf 747680006079299606) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 319523) (lf 837755298369716252) (lf 319523) (lf 319523)) (node (lf 14631403723) (lf 9076473701182937939980) (lf 14631403723) (lf 14631403723)) (node (lf 1675407238955171892) (lf 91264028819492) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506559)) (node (node (lf 3288719377) (lf 8043618184630142189620) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 747675606019506190) (lf 14027448521) (lf 14027448521)) (node (lf 140204310388959) (lf 16375513138) (lf 140204310388959) (lf 140204310388959)) (lf 837759151492251678)))) (node (node (node (node (lf 92918464454789) (lf 927833893154439208) (lf 92918464454789) (lf 92918464454789)) (node (lf 11289668611578937106466) (lf 88520216551438) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 102762974726248130400518164) (lf 9530310670) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326211) (lf 15838576744) (lf 3326211) (lf 3326211))) (node (node (lf 114908697059465) (lf 954873083104755784) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124085) (lf 16375881844) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 13288128532) (lf 8523604055) (lf 8523604055)) (lf 3457327)) (node (node (lf 1286173) (lf 6715425574329711493144) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 8707610875103090622472) (lf 614467) (lf 614467)) (node (lf 139104127590605) (lf 1107967979624480790) (lf 139104127590605) (lf 139104127590605)) (lf 3309929)) (node (node (lf 26940786647049) (lf 6862972508620426952734) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097464460) (lf 130851279847436) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17047683319) (lf 135247849472036) (lf 17047683319) (lf 17047683319)) (lf 734172511369134104))) (node (node (node (lf 1155085) (lf 1080958479508570156) (lf 1155085) (lf 1155085)) (node (lf 134153036562613) (lf 78073982910478) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973385241) (lf 1107963581578117134) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 108858631045170) (lf 3408145) (lf 3408145))) (node (node (lf 1237015) (lf 1080977171206242382) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 639585916293333000) (lf 16980091061) (lf 16980091061)) (node (lf 761937) (lf 1098987168514752532) (lf 761937) (lf 761937)) (lf 3473729)) (node (node (lf 52228882915351) (lf 711654508803112988) (lf 52228882915351) (lf 52228882915351)) (node (lf 57729259987013) (lf 74773770420232) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735727) (lf 9076545766473557393434) (lf 140203907735727) (lf 140203907735727)) (lf 3277173)) (node (node (lf 59927477723149) (lf 837756397881344030) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967751) (lf 78067741655054) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114833083) (lf 108862791794726) (lf 17114833083) (lf 17114833083)) (lf 1116982327987077144))) (node (node (node (lf 112711552835717) (lf 837768497676632116) (lf 112711552835717) (lf 112711552835717)) (node (lf 855785096552431766) (lf 88520752660502) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967070875) (lf 9003083042754686468110) (lf 14967070875) (lf 14967070875)) (node (lf 3473689) (lf 909835981346619460) (lf 3473689) (lf 3473689))) (node (node (lf 31337759301653) (lf 1144052854756982908) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325103) (lf 1071931485487005704) (lf 12819325103) (lf 12819325103)) (node (lf 1876131) (lf 9002704744784033169430) (lf 1876131) (lf 1876131)) (lf 3539273)) (node (node (lf 8191210140627843072142) (lf 8043564128240474112028) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 58829174317131) (lf 8707502790911056789516) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057660081) (lf 1107970178647736346) (lf 132507057660081) (lf 132507057660081)) (lf 3375485)) (node (node (lf 131403519221903) (lf 810740297675210792) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 675618013994729486) (lf 1712209) (lf 1712209)) (node (lf 16980484285) (lf 9002902911963730853926) (lf 16980484285) (lf 16980484285)) (lf 89620667351068))) (node (node (node (lf 96217938927759) (lf 954863187500105782) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639145) (lf 11141390374) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 84669374873620) (lf 14832853205) (lf 14832853205)) (lf 3260709)) (node (node (lf 50031738724379) (lf 5829873772398985314328) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 747672307484622856) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 62129722712109) (lf 10066739222) (lf 62129722712109) (lf 62129722712109)) (lf 3318163)) (node (node (lf 1315075283132653602) (lf 9297996768450533867548) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 59928551710789) (lf 76972793561100) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905641074869) (lf 409636) (lf 136905641074869) (lf 136905641074869)) (lf 734173610343907344)) (node (node (lf 7583703085) (lf 954862082821095476) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 78072305188878) (lf 16174948557) (lf 16174948557)) (node (lf 1056889) (lf 852036) (lf 1056889) (lf 1056889)) (lf 927831144039825438))))) (node (node (node (node (node (lf 1335443) (lf 1080953531370700830) (lf 1335443) (lf 1335443)) (node (lf 11879702697) (lf 8043681238323460374586) (lf 11879702697) (lf 11879702697)) (node (lf 8855378520966094717072) (lf 91268994875406) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2105585) (lf 111063962566726) (lf 2105585) (lf 2105585))) (node (node (lf 113261375783055) (lf 1135007172595253302) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622837) (lf 557089) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 294932) (lf 16980353237) (lf 16980353237)) (lf 3227943)) (node (node (lf 102815008792731) (lf 8043483061248158040088) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105535) (lf 909801896485879816) (lf 2105535) (lf 2105535)) (node (lf 68727060930605) (lf 129752439291926) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)) (node (node (lf 1324083581899038754) (lf 8043735265026314502172) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 100344827939109294114897932) (lf 747674508521160716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135043461982748852) (lf 15838576676) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 819744752043212816))) (node (node (node (lf 110512261243017) (lf 1116985077504344104) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638579237) (lf 9127075848) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907527) (lf 78069889384462) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567))) (node (node (lf 7674638256168252833928) (lf 1135017068199903304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 1071965570347876385) (lf 4094074909) (lf 4094074909)) (node (lf 17114587355) (lf 16375513108) (lf 17114587355) (lf 17114587355)) (lf 3309875)) (node (node (lf 51129237069837) (lf 810731501582188568) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 9127362568) (lf 1630279) (lf 1630279)) (node (lf 1135039063399366828) (lf 1107967979624923158) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3285391)) (node (node (lf 89464347826477860678565896) (lf 7600869293167915466782) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 52232104534031) (lf 1062926485121548300) (lf 52232104534031) (lf 52232104534031)) (node (lf 113643749955258445950812216) (lf 1071965570347876388) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 810737553325326360))) (node (node (node (lf 42333143965709) (lf 819750800632234030) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258023) (lf 88520216051726) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885013) (lf 9076689875064563744782) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 1062960569982206002) (lf 3178773) (lf 3178773))) (node (node (lf 1252030385236410391) (lf 119857706909782) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341815) (lf 639585920856735752) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 130849266532372) (lf 1827033) (lf 1827033)) (lf 3195205)) (node (node (lf 86441664369572614550798358) (lf 9371657643955939688476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259970569) (lf 891787499989942280) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436039342) (lf 10335617050) (lf 131957436039342) (lf 131957436039342)) (lf 3277175)) (node (node (lf 103365905588364) (lf 9371783745845017919518) (lf 103365905588364) (lf 103365905588364)) (node (lf 131406606491851) (lf 891790796242714638) (lf 131406606491851) (lf 131406606491851)) (node (lf 139654889947322) (lf 134151559610406) (lf 139654889947322) (lf 139654889947322)) (lf 756694358065217564))) (node (node (node (lf 918828892453732493) (lf 954862087988478004) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515577) (lf 141297311350806) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 82466727706644) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1098987168515031110) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007063) (lf 5829873768000938803216) (lf 119309428007063) (lf 119309428007063)) (node (lf 17114325175) (lf 82472499068936) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642281) (lf 82467935780886) (lf 66528037642281) (lf 66528037642281)) (lf 3457357)) (node (node (lf 270353) (lf 6863008536317934354460) (lf 270353) (lf 270353)) (node (lf 58829174300683) (lf 9395404812) (lf 58829174300683) (lf 58829174300683)) (node (lf 1153054011597390000) (lf 8707755000186771390490) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3506557)) (node (node (lf 1071961176731410598) (lf 7379508373079091216430) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448841) (lf 8781325797102559870990) (lf 5436448841) (lf 5436448841)) (node (lf 14093889002893308837950) (lf 9076870032243798425638) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 1144003926019784732)))) (node (node (node (node (lf 22541666230281) (lf 774711505823563816) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686289) (lf 8855419042361449857082) (lf 11879686289) (lf 11879686289)) (node (lf 1736850) (lf 8781397854696597929998) (lf 1736850) (lf 1736850)) (node (lf 3219847) (lf 134153707094086) (lf 3219847) (lf 3219847))) (node (node (lf 82208726765350394861289480) (lf 102265520832570) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1531963) (lf 13556596769) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 6979616788) (lf 16980353181) (lf 16980353181)) (lf 3522857)) (node (node (lf 120407194820755) (lf 7379409281792660979736) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105533) (lf 1107960283042971656) (lf 2105533) (lf 2105533)) (node (lf 13429734148749316948012) (lf 82467935895574) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3195235)) (node (node (lf 95668787273890) (lf 9298140883638609985564) (lf 95668787273890) (lf 95668787273890)) (node (lf 130305886871693) (lf 9076545758776975998988) (lf 130305886871693) (lf 130305886871693)) (node (lf 69827109511255) (lf 4563812388) (lf 69827109511255) (lf 69827109511255)) (lf 927831143100301328))) (node (node (node (lf 900812294652502148) (lf 810742501865848876) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987412501) (lf 747674506507853836) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856315822102) (lf 1062927584633176078) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3178765) (lf 108856349327410) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 112161125482572) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 6124949611188743929864) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 111055640870932) (lf 17114587295) (lf 17114587295)) (lf 3391803)) (node (node (lf 990879889489084556) (lf 7527172385566955733016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468220762757849154) (lf 129751499767816) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856929839) (lf 84669374955546) (lf 62129856929839) (lf 62129856929839)) (lf 3408241)) (node (node (lf 101166882300070) (lf 9150395795362336374814) (lf 101166882300070) (lf 101166882300070)) (node (lf 100949364644900102929465414) (lf 9076707888363561631756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905775325369) (lf 130849266532388) (lf 136905775325369) (lf 136905775325369)) (lf 900803493190197272))) (node (node (node (lf 9887797112474236461066) (lf 927837191689322542) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 93694038668630720082395158) (lf 1062927586042937358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711884953) (lf 1062927584633618446) (lf 16711884953) (lf 16711884953)) (node (lf 3326229) (lf 129749620686898) (lf 3326229) (lf 3326229))) (node (node (lf 819742003801809042) (lf 139648916504662) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228309039) (lf 74769206771720) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 1108016358136594452) (lf 1810641) (lf 1810641)) (lf 3342661)) (node (node (lf 105014032031895) (lf 6862963500321660567580) (lf 105014032031895) (lf 105014032031895)) (node (lf 972891882211819656) (lf 1062924286098735112) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 111225898279995991999184976) (lf 135250265948186) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3424633)) (node (node (lf 1062952877965025420) (lf 8043735266125826129950) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405532684431) (lf 1071934784021889038) (lf 131405532684431) (lf 131405532684431)) (node (lf 14020102025498824900700) (lf 1071947978161668134) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 819744752848519196))) (node (node (node (lf 25840603766799) (lf 1116991674574110772) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 10805788698) (lf 3825639465) (lf 3825639465)) (node (lf 6241869853) (lf 1062931982679457812) (lf 6241869853) (lf 6241869853)) (node (lf 3408159) (lf 1107996566927245386) (lf 3408159) (lf 3408159))) (node (node (lf 972878685320454280) (lf 8043483056850111528976) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516153) (lf 7453160220494521352200) (lf 516153) (lf 516153)) (node (lf 1621357445551554600) (lf 1107967979624366102) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3457359)) (node (node (lf 1319057) (lf 7527109337371195686940) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 1107962482066096140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528305913909) (lf 1098962979259219994) (lf 66528305913909) (lf 66528305913909)) (lf 3408255)) (node (node (lf 1450033) (lf 7527109350565335220276) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 84671925010446) (lf 5436416017) (lf 5436416017)) (node (lf 17114783967) (lf 852018) (lf 17114783967) (lf 17114783967)) (lf 810737553727979550)))) (node (node (node (node (lf 1188989885655154697) (lf 837761900606865448) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16174686353) (lf 8855355999663247949896) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 9530015758) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 130855440597066) (lf 3285391) (lf 3285391))) (node (node (lf 79724190736521) (lf 1144016570873266234) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325083) (lf 15839010924) (lf 12819325083) (lf 12819325083)) (node (lf 6376087631) (lf 1107976775717404692) (lf 6376087631) (lf 6376087631)) (lf 3506477)) (node (node (lf 981886983952629915) (lf 7379454317788934766616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9445588753034933305504) (lf 7305658325498614562824) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104396091597) (lf 1062931982679687190) (lf 139104396091597) (lf 139104396091597)) (lf 3342691)) (node (node (lf 22542605918217) (lf 8043537107742221467678) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769868) (lf 111060070252556) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1684412239320891446) (lf 129749620244516) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1116982327450206224))) (node (node (node (lf 1812062219) (lf 918828892922937388) (lf 1812062219) (lf 1812062219)) (node (lf 134153036562613) (lf 1098966829160628236) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401673) (lf 78072305451022) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 134148203774002) (lf 3244303) (lf 3244303))) (node (node (lf 1243022086335823893) (lf 1135019267223158860) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091067) (lf 8707493781512778776584) (lf 16980091067) (lf 16980091067)) (node (lf 1056863) (lf 6979878932) (lf 1056863) (lf 1056863)) (lf 3375425)) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 74771354501128) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 91269800181786) (lf 69826438094895) (lf 69826438094895)) (lf 3506545)) (node (node (lf 101166882300040) (lf 7527109338470707314718) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912858300615) (lf 9076861010750892507148) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153058410315055288) (lf 1108016358136594468) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 89620398915608))) (node (node (node (lf 95118293082253) (lf 1135002774548742190) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642742935) (lf 1056788) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810651) (lf 8781713106670514438158) (lf 1810651) (lf 1810651)) (node (lf 3375385) (lf 1099008059235991602) (lf 3375385) (lf 3375385))) (node (node (lf 100066162565266) (lf 1144046257687216240) (lf 100066162565266) (lf 100066162565266)) (node (lf 8523341871) (lf 891787497707831304) (lf 8523341871) (lf 8523341871)) (node (lf 1712289) (lf 693636810550755350) (lf 1712289) (lf 1712289)) (lf 3293511)) (node (node (lf 8191075032088930599054) (lf 9297933718055750565916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118761216090248) (lf 78074720927756) (lf 118761216090248) (lf 118761216090248)) (node (lf 132507192107217) (lf 84669375070234) (lf 132507192107217) (lf 132507192107217)) (lf 3539321)) (node (node (lf 11142328850567662002190) (lf 9298140884738121613342) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8781650092566125297806) (lf 6124994650483552600078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 114852675792886373586534460) (lf 1098969576328691750) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 918823944650850332))) (node (node (node (lf 43433863667727) (lf 900819991971561526) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 1318948) (lf 8120639529) (lf 8120639529)) (node (lf 8389369933) (lf 84665750994964) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 1108016358136594536) (lf 3522847) (lf 3522847))) (node (node (lf 50029859676187) (lf 7822230214356251344912) (lf 50029859676187) (lf 50029859676187)) (node (lf 499745) (lf 9076473698983914684424) (lf 499745) (lf 499745)) (node (lf 7449960523) (lf 747680008495218710) (lf 7449960523) (lf 7449960523)) (lf 3424599)) (node (node (lf 417827) (lf 8043618171436002656284) (lf 417827) (lf 417827)) (node (lf 14631420107) (lf 84671790792716) (lf 14631420107) (lf 14631420107)) (node (lf 139104933028053) (lf 1062940778772611108) (lf 139104933028053) (lf 139104933028053)) (lf 3539327)) (node (node (lf 7583703087) (lf 900818887292551220) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 9529753614) (lf 16174948559) (lf 16174948559)) (node (lf 9445881518900173848766) (lf 16509747250) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 837756396606275614)))) (node (node (node (node (lf 110511187370117) (lf 954855490918711336) (lf 110511187370117) (lf 110511187370117)) (node (lf 1378131176279400482) (lf 10805583892) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16443449557) (lf 129751902421006) (lf 16443449557) (lf 16443449557)) (node (lf 3350935) (lf 15972810856) (lf 3350935) (lf 3350935))) (node (node (lf 114910844559503) (lf 109962102227016) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124077) (lf 16509747233) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 13556596756) (lf 6376054815) (lf 6376054815)) (lf 3506479)) (node (node (lf 15944730714125) (lf 6862999526919656341528) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918762827842) (lf 8781397851398063046664) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 139104127590573) (lf 891795194289618966) (lf 139104127590573) (lf 139104127590573)) (lf 3342697)) (node (node (lf 57727649128485) (lf 8043564129339985739806) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472298815628) (lf 134149814779916) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16645021878) (lf 6979878948) (lf 16645021878) (lf 16645021878)) (lf 734173610880778264))) (node (node (node (lf 24740152582155) (lf 1116987276527599660) (lf 24740152582155) (lf 24740152582155)) (node (lf 1499191) (lf 9529729038) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 7453376396575170412558) (lf 8120901705) (lf 8120901705)) (node (lf 3440913) (lf 1071965570347876402) (lf 3440913) (lf 3440913))) (node (node (lf 30238650343447) (lf 1117005968225271886) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 78074452492296) (lf 12684992669) (lf 12684992669)) (node (lf 1056857) (lf 111057654333460) (lf 1056857) (lf 1056857)) (lf 3506497)) (node (node (lf 34636696870927) (lf 8043492070646436053020) (lf 34636696870927) (lf 34636696870927)) (node (lf 40136939708425) (lf 1062924286098292744) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507191861423) (lf 10335174682) (lf 132507191861423) (lf 132507191861423)) (lf 3309941)) (node (node (lf 11068532865974057410572) (lf 8043618172535514284062) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 131405666967695) (lf 747675606019375118) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980336827) (lf 111061815083046) (lf 16980336827) (lf 16980336827)) (lf 1134996726496591896))) (node (node (node (lf 112711552966797) (lf 900818892459933748) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 10066599958) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794251) (lf 9076870019049658892302) (lf 1794251) (lf 1794251)) (node (lf 3490073) (lf 1062958370958917700) (lf 3490073) (lf 3490073))) (node (node (lf 84626873552489231146975240) (lf 5829855753602429288464) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819325087) (lf 1098953083653881864) (lf 12819325087) (lf 12819325087)) (node (lf 1867938) (lf 9076491721079005593622) (lf 1867938) (lf 1867938)) (lf 3244363)) (node (node (lf 1318945) (lf 6862999529118679597084) (lf 1318945) (lf 1318945)) (node (lf 43435877294091) (lf 8781289767206029213708) (lf 43435877294091) (lf 43435877294091)) (node (lf 1153054011731837136) (lf 84669375217690) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3391869)) (node (node (lf 131404458746023) (lf 8043618178033072422952) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465229) (lf 7305586271203111387150) (lf 5436465229) (lf 5436465229)) (node (lf 139104664527069) (lf 9076689888258703278118) (lf 139104664527069) (lf 139104664527069)) (lf 981874339434151964))) (node (node (node (lf 113810124972175) (lf 100066497577014) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639129) (lf 17248337958) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 1062934181702746132) (lf 14832853197) (lf 14832853197)) (lf 3309861)) (node (node (lf 50029859659787) (lf 6641530511643681980440) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564861) (lf 9127100424) (lf 1564861) (lf 1564861)) (node (lf 68726792478797) (lf 10066886678) (lf 68726792478797) (lf 68726792478797)) (lf 3375457)) (node (node (lf 1315079681179164706) (lf 9371783744745506291740) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 42336231399437) (lf 1062926485121433612) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664461525) (lf 557092) (lf 139104664461525) (lf 139104664461525)) (lf 756694357259911184)) (node (node (lf 3288670225) (lf 8855392017465150701620) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 1062927584633061390) (lf 14027432081) (lf 14027432081)) (node (lf 1056881) (lf 15838576708) (lf 1056881) (lf 1056881)) (lf 954852741804097566))))))
set_option maxRecDepth 524288 in
private def p26376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b635a862c8c9b1bf432646338dfa18ca377c7350ddd1b9e39a86e68d3b1cd434e46958e6a1a5237bc7510ded1bee3b086fa8dcb1d8437246af8ec21aba37cc76d0df11c66393873c8c971c9c32547158e8a1c8a318c7450c611c2e3ad871a8c571d6c31547058eb21cea381c7590e31136e38a84da89871c2c26147018e0a130a37fc70309851afe38084c28d7b1bfc26142fd8d7e0bf230ec6bd05f9000630e8000828f05840a3414982c205220a2c1610289024e0b380928c0305dc74c422182ee08820c4c1750311061e0ba8186865f0c6c197414b82c2052a1a9c60106a518163028eb8942b059c50a4ec78bfe3ba23a7c1731da9181e2228ece8c070fec76340a782de029a052c16f0149028e0b780a2825f05ac097413382d604ca0aec16902b905660b481588acb181c2b245638c0e158a2b0c6070ac1157e303855e87db17fc1f640ef82da03ba075c16d01d5063e0bc818e8bc3180c2f045b98c0a16e20c8c1790321064e0bc81928bef18042fb45b78c0a16da2dac6050b6916ce30285b282af05a40ab415b82d2056a360c2fd09861d3c36046b78d6e0bf2791c2fd0d861b02790c3cf06693c7e04b806487b702a40a6811a87ab07546de41ed87b613241ea41e983d20c0c0f64f1d83aa0eac308469b8eda1a6a78dce850cf53c6600e80828da73a14351432b8da60caa31cc6fd0c713b6e0b98eda9e2f10ac1974611806e18422cbc5a50b2d1d1e23083768dab0c6c19785970daa1c9c3a3418182e6060278ac31b06553b6e0c0867989b63b6c33c4ef382e63bca392c7450e493a3e73f86c6844705dc1114e878152053406b4a1986363a1a342c6850311285e0a6808a8e2f1c5c26d47118e223a3a4f2c07100e6267a31bca1913ca141c50b4611827201ec00086110c6d3c4e0b180b104ea0392788c01103f6011477f457f8afe137a1a9c4a70bed0d461a884d306a53c3e1fd847f09b1154e2ff85529e1b07dc2a8413582d604d2785c2af0ba93bde2618ef702953c260b3804708f204b2656c1630556011409646dd845a08cc656464184f2110c261864101c11a3634681888c8b191436186dc9df31cdc321c7090c85285610183f1012127660dc8068938f11ec77c897f0bad26460b282790886038477d85aa92ff1d9c335c7090cd5251e4e3899112fe04044a349c793b2271c07b8a148cef02ac20946278c4e19da754c4e704ee3aa42aa49d981fa03d44ec4f0782120212782c2af08f6174c77185a69e07059423d80af1df119960b286648d770bf407186bb0cb71d4432d4f018d760bf277fc16501ca025477ec65b0ea218fa355c76d0d553afe75f812a9df71d5432fc7090cbd3be6157812c9dcf15b47734ef78cda1bfa77ac4c30c83196c3a887028c47188c320466d8eda19b2332c0e50cca04b23a1c6a30eb61d0a779c3251dc205fa753c6270c891a4e0fe8507055a07042aa8ea70d253bc61208eaa9ddf1b14192470d8e1a136a332c6650ec21962399c6230e651cc600580088db71b6c3a887308d1f189c3474eed81520022775ce910da13ba610183f10aa93b9e15485d69dcb0abc23d85ab0bae3b8e3a6875f8ec21d7a770c67f0d9b1bf43664edf89c2137a330c6270cc13b7619086c589b61b1476dc7590e193b6618e803906d51a960a681148033006434186298eb218a2183c6030c02170c23183068d1b1a34352832c9daf02b40044ed584660602769c60109561362761cec11d85255e76982a3053e255a769c94f055a25f2768c2fd0b52188435d4ecf87f60d3a766cebf025904c60b581309d97130c2f3876b0dfd3b260b582b505b60c5a73dc311060239ea484c07300e224222b3c6070802159a763c485072d246e303856692232444037891a8d731ae417e4ec58a9a14e2761c19303593aee75d82fc9d8305e40d64c97848a325a3a7c6270e151886310874e9d7f130c33287610e011c1e3b086928de31d8437846258c4a1c1c26146e98e121ba275ec2fd1d5e3aee35b876b8eda1daa328c75b0ca13ae622585b68cc71d1433140e982da03a20aac16902a93ade1fd835694ff29f453f83169d6b0b6c14c40ed82da03b2759c7450c6d3ac62f685a08d5b1db435645eb8bf212842f54eaf8bf217aa756c7610cc93aae2ff85531d530bf439987350d793a9e3b0872e8deb1db437a4ea58e5a1bb63b686ec8e431d64390470f8e1e136a32ac7270ca91b5e37e86d68c3f187c34646a58c3e1b6231ac75b0c69185e35286170c2b185400046df8e8a1b7a751c0331d2f0c94305c6c50c16182630480008d03187c3404e8b80023a2c0c046478eb2191a0c5c17503151a1626d86850eb61c3a0c5c1d503150c1e3018601060e1712111c4db1d2e088a750c11f01753a7e73f86a28e271c4c26d4e9d8d423a6e3ac86789d3308b4110462f8eb218ba74bc7131d2b1c9c35246118e8a1842741c097010d0c3e741836e860f0c3c18382988dc31bf4370461386da1b7c3098e938c220002741ce830dbd3a463ac86c49d1f0c7426d4e8d8316183e30786848c37136c38a86198c3618640004e8b8cf21d643044e89807606ec1c0811f00a53a1e19786d38da6183e307860d8c1a0002742c75b0da53a0e3098e818e22136a73fc75b0d0939f60ba818a843b05dc10e421f82ee087a73dc17903c90fb61f6820109d2154a73cc18d035d) (q (ReplayFast.packedGroup 6 0x279c51dc06f147540e6189830d0469296605880af1dc1245e001831302d20c540b68a81145629e40d68a59032e245c06d80d114c51ca61418728839b0c6430c41cb83960c2c0e64f6989ee3da281bc20307e2154a81ac2e9095e14f42fb4efd84f2110c0718efd012540ce03782d5029540c613e8207031a06d2817c2790b4d40b6257815c9cbb0c6418e8e5ca05712a42095029888a0cca813c6cd0e393d3e2b38f4f12354096804856520471014016502187960dca80fc41b064602e480cc64f0d9d1ca613d81908c7318e43944e3f86ae0cca71dd0191c7e0ea41d58e3a9c7f39241d28e3ea03b0bb4257815a9e5f0cfc797501b8ada346a80ccc3118520e8c615501785d63dd280ac54320271524105891aa0230dfc190500f9f0a174a806c379009d402e31586c7064540262008564a00f07840c94e3d9c7a0cfc719439d883632621ccc39d099e0e62802c17302ee35f2801c33f06413dd62558f74a003036c00d4f71889a3dc27ffc4a508253ff622f84129ff70ea41b74ff985023b7c2dc4ff7856a04340984ff5895a12bc2a446918d361a427f9c20d056608ea7f8c41b06452a160bb8a849fdf0de4192468d86361a327f6c33d09de3c5436b871c8abf10042af4feb8bda167274ec5450a923a740c74fe9863a0c3a7f3ce7f1d0a0cb42c981889fcb05d41228f7e9fc7025c0058f1f00c63f8615f81309fbf0a042dc4fd38a0e3f4a7eec0ab081d3f6e14585b89fb31c1c0df4fd788f6012c285812b12fe17527eac2730ada169a7e9c1fd0aa13f46227828d01dd3f3e22680d29f9b113c0754fcb889e16e27e4c45f06e911fe23f848508213cce0348063041e0292787c635132201ea183c3071e653ae61838eb89d930c1c78744d9860e3b2218bc30709b108ee1838316847308ec18482388c17182c1914fc786f23f161d083729f873ea44eb4fc181ee25f27dfc6cd0e7d3b861918ee102fd3ef61d08f149f77139c0bf4fb98632186a7dbc829104a141c4074ecb89460b647654fb585b217a27d8cfb10649266e3b585e89307260c4e580f5141126660568463022924c6498899b01fa266237cc0970055114e23685d30eba1be42294fb38c4619a206ec0dd0d813ec60b986c49f5f09e422185a90aa61d4e39987528d0b05d43424fad8aa63be4049468d82ea10ac126868c9f57091410f4fa9942603d44c74f1f80163c7a322c645069119e60b9856d0cf205fa7d3c7131f4b3a5410f4fa38d9a0c8a7d0c37900d13e7e274817c84cb099419146398c7201ea7cec46106e93e6e0e480609f3305e426f4ebf82c60aac0258ebe9f2f002c76b41878332061a7cac1af00593e4e119817e8c270c743094f91878a0cd27c7cee103013e360ea81869f1700dc30c4f898d8a0c8a7c3c8590a62214a066c0cd02b13e163af86be9f073b1c77c8a149f0319ec73f81889eff183c0c44f7d9e2a18b436c4f7b871e0dca7bcc33d1e5d3dde7758f149e5f3c5479786d09dbb0cf476e4f758a8217da7b9c2e902b53dc6013828901dd29265238a4909b13dbe23180ad08213db61718f6b84fe097a4e3c1d1138d3da61d1836a94cf0cdc1994a6594ce299418b4f3986fa3ce27b3c41508a210427b2c23f03213d8e08f80530c623a4a7b0c247031134660558d189ebf0b7c14c4f5d849a06227adc415081d3d6620a840a9eaf118c05684129e8f0c747a34ea5876a3a942a94f558b4a13c22b8c5a50ae12e1e1c0837d170d3d4e22480ea9ea3152c2774f4f87ee0cc27a6cebb0bd13d2e1a3875a9e931b7c1b64f479d263cb436f876086a717242e282e706a53d162e585c3056e17827a1c00b005d3d0619082659dc205f2131c2650602098a79fc33d06413cf619d842506593cee0318205057e072279cc36d08a2104420a83249e6f066c0c44761866e1d8279ac45108253cce22b845909b13cc614481ae813302640304f2f9d220c82796c60b06411c461b586df0e213cae1fb85629e5315342774f2784923c32792c20903cd3c4e33a82fc9e231bbc3804f0d845a087a286c5cd0a193c2e04b802c9e0b08fc774c19503213b9e2d285729dcb186476ac6a7043d3b3e0a6808282a3064c0c7815104fa098275cc2951d713b36117821e9d730a5c18b4ea98e9a1d7c2e94e9d87ee3a723b0c76106613a7610a891a9d33068c0be49c7847e064a4c8c3a1066924460f0818e9213087c74e81808d3b1a7430e476d86fa0c923b0c3a106d51d6e1be83208eb3154439987008ea30804754474582c63b3239ec3ef1e211cee2fd8f048c830594320473582c6271a393c5fb1dc91a4e2fd86928e472424488471b887a3c4a384c5ff1e191bf62fe89908d8717ec78546b58bfa3b9a192c319064916ae2fe85aa8b5317f42d4412b82c604aa094c163025104b60b1812c8bcf17e42f345e98bf217a22f2c5f90bc9023e0b3808e863f0c6418f432386320c8a190c3190641169e2fe85a68ba317ec2e8417d82e605f2196c31b065905fe0b9817e812b059c04a409182ce02422a7c5ff0a9d15562ff855481cb059407240e182ca038206fc16501bd038e0b280e28ba717ec2e945d78bf6175a2e7c5fb0b9d17562fd85d486d70c741b5436d863a0db21b4c31d06d10dbe18e836e8aa317fc2a846b38d861aca34cc6c30d3119d6384867480031ad400046a98d6a1aa2327c6b50c9d) (ReplayFast.packedGroup 6 0xc542ff903c8de7022450e89d50de605b4496816b12ee05bc47c8169137e1354189815f05fa1ae432f875f13a2277c007871b141a26342dc49d1811228744ea86f302de23e481d89d107e2283a50ec169137e05ac16c82d1128e412450249d582d602244bb8169137e0c3426882a7055e27d482d8fa893a305b4496816b12ee05a44df84d502be0bf435c865f0ebe3f6c4c68a0d08ea10f405886c1027a03824d6c65f0c86110482c498d8ad215dc7d4847b0ba51bce0b788f9040640ec507408982d2244c4c680f50112188621d89d0839f05a40b582c7059a26cc8248946811305a44c680f502de23d415089130626057c0b5830d0de6265c00781ff04ea41444a3808913a617fc1f889e5058e26cc82489d509ce073c77f8095015e18fc4d686210b5615a411e41cf82d205ac1868315007a01140e7893093cb09d40ff800f05fa3dd43219054811305bc0b488f502be135c18a85630a76273c4e68089133e0f944f282c9143a40e2828c91304ea05bc0b480f511ea07fc00782a102be135c18a85f9059a3dd479182fd023e1ddc3218095096a0fc42f489d30a5a158a379c169131a03d40b788f51226057c0b5830d09a2414c37982ef04d609e413889b313aa26b481d89d307e241244a390510b1a274424e85e70eea189481f905b8af21782828c4d5062616da824c4d50626166c2db46f3931a03d40b4816b0de60b2416382cd133e26cc4a38f09831a3c042f68313060a097a780c315060a079a4e7c4d7062a14f42b146f3931a03d40b7816911ea1bcc10190508de7263407a81691e1226b4489816f11ea057c82982a11e02196c17e864320b240ec4e9866b1e461bcc3b4880501f22a1418684d120b617842b48583139e11d420e4f0982be263407a905305423c0432d8913015e4124072441d81623c24796841ca0b7263407a816902d60c3418a903f13ae1b0c28381c91261416600883ef20af039482ac11f0129414e0b485ff20a340ec4e95049931a05a407a891302de23d400889c9143f003426a84d706ad263e01e839e931b244c189816f02d2057c0b5830d09a20c5449f88ef059641244c785e1131a15e42bb8965130e0a7413880b3087a287c7ba894d2076262c1018f010cb60394827c00d036d3dd600781ff1cf30874072498d89a20c340b59049131e17840b4893f0596244c26b8315131a246c4c585cb1cf20a7c7ba8954a09b00f404a4f75861a0c540e44e7982d605bc4778203088609e42fe856902d224fc265815f060a3c8c35b87570d3616ac81784e70b1a25342fb904d1cf201bc038895d1eea261273cc52d02d205ac49f815f1e26075c4b58e7912b941360b58169127e127c4c44e7986260c5473c4a9b95362a542a68a96a09715f44c350498b9a1722128c6b70d560942823c6ff0dee10ba822c16f02d223c410189c092f705a40b589c301ee25ea7d9c16902d63eca486c16f02d223c41f883e5138214ec4dc490182d205ac0b6890101ee2432821ca15023e0382820c98d01ea275281fc0f508f6275a489c16902d605b448980f5120d40f648d8a0ea077135c18a891aa073024c7e0c6230c393c4e05f826b1e26052a7d9cfc113893ec651286d91e293e6e3868705045e15cc2c98fa69e87117c7e4840b090a40a418b4e3f862a0c340b5816f1f352a8624181309503120c7f04a79944638fa538c28514c711240774a5d821229262418132948b028c7a180a494770a1c2be85b8945700dc0004a2582ea0002187c4f700720c3a511c33307ea0cd2280c1730e9e08cc26d85010ae9279e15c823493b70dd41f98376933317642e449698e1619ea187c31d07520c3a4b0c1cb106d1a9600186a492970c841ae8f14925f13cc386492b8c9619f248cc3191f61245e3928ec4921f17b42a1490382de05a41e2808491f7103c2bd859c91e7065c7a0486190c223ae0b4816b1331238e0b4816d01560342430ca91007629ba1b4c6df06d11ebe546833f1451006e0018a350016006c52a816f02d223cc0b688e302d623ac189830d062a0c1406888fb018229745118a6314b2068c532421d8cb63c02079c4a305b2052200dc01b14a901b615785d280372a2453b8a35001628a40b6816910c2243c0b58903146a0874079806d06260c344a583230d8e1b3c315864f003602e40ff82a702f6246402e892f08f20fac0958fb301210876001800b043a05b40b589030f5e2a1448b80b50c15245e189830d02da24aa10ec16d0f5e2a145158a79122e0a3c30c86a70c1218a400d8195032e2a040c8823f154208ac10e494b816a24ae11a8920922f05b40b4890f02d6240c089892b01ea29c2430ca350016000c4f3894b1456036c531891710c208ac550486182da05a4067823f150a0c4c1868aa1046a21847724917800605b40b4894b146a002c51580db14c6033c00789e709aa132c189816f061a135c2688917154208d411589a513b601b40c680831491252e0018a350016252c0078a2892b706e40c0494b93ce0c4c0b4816b062a05b452c8937129606b44ad818d019e25a405f8a6092b705ac0b4893713ce0c4c0b7830d0106256c0378a45046a08ac4b049e7862605bc0b4816b062a05b451280db001e297406789e7126e252c0d6818d010628ec4ad49e782da05a451280db14ba033c007831302de0c54057903913b626940d6818d0106))) (q (ReplayFast.packedGroup 6 0x1140fd8569024205a44df80fb09aa057c65686650cce19ac007865b13be03847ed813b0d3e17f417e441d89aa134421143a98846283217ac56909aa0c4c18681250de616e434f856d05e90bce09286f308f605bc47c8169137e022427c84cb09ae0bcc507851b14120fac02383a90c461b9c048838500d601bc038835913d2282c29f83d6875305bc47c8089024a1bcc1798a0f0a362824023816d125a0c4c18686691e060bd611e89f485e717ec0b788f902da24b40b489bf01f61354189815f0c8216e434f4125824205bc47c816d125a022428c8523141e28240238479024a19a4096841d015e27d2092c16f11f20fc4101808909f2132c26b86230dce1ccc50a83850aa201ac1d483590a5a0f5c505412181f6022417982f5055604941538121055e278c4fa8a130a32283c3ac816f11f20fc40b6892d09aa3bfc21e8443141a28ec34f475982de23e40b6892d06260c54006800f036e277a372c6bf0dca0e123aac99901111bfe0b4816b131603d44e9469f81f61a7c50846f381f605a40b58fc28de33a7c0c446b39d42191c304469f82d205ac82045a781f605a40b58a05136203dc4b34581811217240bc857f8a3a137a27dc6b30ed10ebe1e58376869f080c2a842f184060fc43ac41d9871e0dd208bc34f0035040e13c84431da103ee0b4816b022e29ba044c16902d6045c53785cb075e14b4178816b011203ec080816f02d203f4473903b12820fc42ff87c302be0c3426884fb020640dc39b857f0c49040e04480fb020203f41d782f102d605a481d8941020617b40b5816902da23f43e184d506260c3426885b7128609e42728937143e07642bfc46d08d225144ea893a83b313ec296816b02de05a447383f1040617fc0b688fd0f861f14542815f061a134437f87010cb6188c39980e5012a154474986310b0225142f081d90afe24cc059893a8b033f4c282805289f705ac0b4816d11fa10ec49e43af82d6022407d810102d203f481d8a9b12810bc604480fb020205ac0b480fd092a24f20ecc58109bd03ee0b7816909ae0c540ec88f10de2172c044890105e225ec22182790d3e05a40b581d9126a03ec23787f7150a132c0af830d09ae134418a830512fa18943aa8767075e158c2fb89c10b1a169c2b485e11f661b0c27d861a875f1a7c044890105e225ec221816902d6076449a846f02be25f42618ea702de23c437989b9075e273c4ce81f500e625d404843af82d2076437989b90a5a1a7c044890105e225ec221816b126a11bc0af897d0986198475386bd0dda189439b827901f605bc47887f7150a135426b89c1208a154482c89bb136a00341aa8327075e271627a861a8de71a7c044890105e225ec221816902d6076449a846f02be25f426186611d4e09e40b788f109aa135c379904520b226d44dd89bd801a0d5a4ddc6611d4e415a4bec08902d207644c746f389ae0c5429d856285e31a7c0b481d901121bcc4be82f1131f12544de469f82d2076426b83150bfe1a7a4bec16903b20224480843b137925d60b4816f11e205ac49a84d709a200f4023839f136d1bce0b4816f11e2135c18a86f187e21a7a178c08902d205ac0ec893508de057c26b83150c4a1afc26187671d5a1bc4753866105e21a7e48d89c085e302240b4816b03b224d407d846f02de23c4480830d09ae134410182f10ad217847d986c30a0a26dc20e89a3131e3c0a20ec313061a08f2178c16902de23c40b589350fee2a1418684d100da27142f085770af226ec4d18271054e416420e41d98b9605ac04480f709ae0c540ec891b12f10766178808909aa0c4c379897503b225ec2f685b683b314b40b7816b01ee23a44ac806f07e2080c2ff87d301fe12644808a8502be110c4be86250d7a1a7c39b866d03b2154c81984e7017e3dfa4bac08901ee132c18289748de70bc404480f709960c1437989758bee16344ba897b12fa0224480844304f205bc0b580f711d20fc410185ff05e212640af830d09a20c5436086250eaa169c2b485e10392255a4bac30502d603dc480831302d20c3418a816d2092259c06a80bf14d229ac2a68a648de705bc0b580f711d20fc42ff84991202057c296854112e201c44be86f312f641244b38975017e10ec77b46f388861bca4bec16b0fa20c34268846d08d225f44b989d58afe1782379c16f02d623a41f882030bfe13540af84d70c4a1af426187370dda3a9c2a983b501261394193800d06aa25b2178c16f02d6022407b88e9120205a417882d9027e04ec16a82d1128e25644b389cf209225e44bd83f11dfa003c78489488113022426b83150de640f24e8c4a31f691c6e75485aa8de705b4044892d0de6284422182790e3605ac4bb816f11f205a44df815f061a0c5410183f113a2050c15581c913c527460b6892d02de23e40b489bf027e04ec16a82d11dfa27a4502898d801a003c81889de8287050c1f882030d820bf409181270c86197c50a813901c1050e10181428c83080c2218279055e19040a1c143028204f417e86430cbe410a320c2af08f60fc4101844304f21b04261813f02763a9c50a811f0c811bce38d808902da24b40b5816f11f205a44df84d513aa1bcc13a826b04e2277c50289f520764124507894707e2128c7ed816d125a05ac4bb8169137e057c2b4857d0af228347d48475087a403a38dc08909ae) (q (ReplayFast.packedGroup 6 0x3c0ff81cf8246130c7538092838305bc0b588e909f2057c25e83eb12de146c28b89571f663c8c3b485d48287172c0b48143132a05bc47880e5011e03ec04481c107d60fc44db89c10a2e17220e0c90102d205bc478800f03fe05ac49a846f04f2110c2fe84f902be26ec39c84c3092e26e40e08141138107062738ec6828705a40b788f109ae0c540a1904503ea267417985ca8287172c047816902d624d423780e501f6240413c84430bfa050c0b4816b126a05bc47884d502be135c18a81c1138215940a0852d121a14f44dc86bd098626743768ea70cc226ec03983b520b20034193835513690706189815f062a0fc4261904f1375050e0b4898f011d050626b83150a761592072c08f01f61354189816901ca03dc07e89c30b72039407d808f01fa03dc04484e102d21fd426f40e5811e03ec26a831301ca1d542dc4127847a257a072c16902d625ec0808942811f03ec044816f02d6023c3ef897711de03940fd820312aa1bfc28a84de824704e40a08ef501c503960b5808f01ca01ac0b4893f02de23bc037895d00e2261409185ca824b110c13c86ba82470c54182854103d503960b6816b011e241c0b788ef01ca003c4a68121801a0c4c18a81b681cb05ac0b7808f11de0394049864302d224fc0b6890702421a7c0938efc824304840b5808f12ee05a449f82cb0fbe02240af8123024a0bf414f89550a3e137a092c16b011e25dc3ef80fb011217fc37f851109bd048e0b6816b011e241c135812512d504862e3816b02d203ec379812108ee260c047893f02de23bc0918985028601bc4ae85410b023c020a1c08f02d61bcc0908169096625dc15185fb127e0b2c0b6890702be3c4c4b590490d3e09e417e86750296049e0608988824705ac04786f3024211cc4c3816901f611dc4c184b312ee0a8c2fd80e5127e0b2c0b6890702de23bc0af80711e2625ac824869f04f2187431186ef012602440068011007a2604301860706b20c9c1d841218de605ac0478977054617ec0728169127e0b2c0b6890701f6022427c84d50626057c2ea875d0ece1da43b58f2304d609e4138896b0d3e259482489470946179c312858d087a412c2da40e582d6023c4bb8169127e0b2c0b6890702de23bc3ef80fb011213e426a815f098212f41f583f113061bfc28d85170de6255c2ea87691e4609ac13c896b1ff21a7a047c0fb011213e4542816f02d2048448980f511ea2014093814302460bbc16481cf0d3e110c0e086f3207e1b0c3b187650ed2196c31182f501ca26ec071811f07ca184404742f581f6048407a816902de23d448981270286048c164899f058e0bd44d941c181f6048448980f5024e050c09181cf0d3e110c0b4816b059a251c164899f058e26cc0b788f50542022427c84cb02be135c0e086ff07e20be449885231396011c23c83a90e6e190c374862501220e141d3806b06b227342a083d6875305bc0b488f507e20c541828555069e139c2968997070f06340f342f987e201140df86970c86025417ac00d001e40c44cb41c182d205bc47a816b0a2e14644e58067008e28d20a1c16f02d203ec09080f511ea02240b585ff0bf61bfc4eb85170a32272c03380471435049e0b7816901f6048407a88f5011205ac0fd820312621bfc28c85c8824705a407d812101ea244c310816901f6048407a8913024609ac13c89b30d3e049682485ca824705bc0b480fb024203d447a82a1122613540af84d70c3a3c8c35c82fd0d2a1b9c39987691d5a197c4d689c9024e279409281430d82048c4de80e4828703ec09082a1011213e425982f50aa21bfc0a1816f02d203ec09080f511ea0a84489808909f205ac28c85171262272c02281c1195a29641c342f5896601ac0b480fb024203d4401816f11ea022427c84cb09ae14b41d689cd07ae0d642e4857f1396011c1c2412582be048415086b9024e3c8c3b4861d0c4605bc0b480fb01ea23d404484f902d6049404884b3008a011c49889830a46050e2ea86f2824f05bc0b480fb024203d447a82a1011213e40b583eb07e2260c37f851b126201147ec41218112266409041258c3a1b043118127012104860b6892d07521a7c22185fd05f204840b788f902d226fc07d815f024a283c10183f1028604fc09d82d505a23bf44f4898d0b4d04960b489bf01f605ac26b8315024a0b6416a894713d20bce29e8564824b0ea434f85fd05f20bd4090816f11f2022427c815f02d6135c18a8565024a3c8c179876913c6011451b80670a2e1bcc23d85d6824b05b449683a90d3e110c2fe82f5024205bc47c8169137e03ec04484f902be05ac0fd81f513c627a4092851b0a7a1bcc504894708f6175c1f584a31f090ea626a83130b720224270889109bd0be617a812102de23e40b6892d02d226fc07d808909f2057c0b582f904d609e413885a70d3e27d4824894709460ea42bc857d0de6283423d843d0162175c39a8767008a011c31289e313060fc428d8a0e875305b449682790d3e09ac2d384d51fbd0bd60b6892d09aa15a417a826b04f2169c7ef869e85eb13442b4816d125a135417a80b107510bd60b788f905ea278c0fd812102da24b407d815f0a7e12fc25d8443195a1a7c3358a1d05f914fe0b788f905ea278c02281fb02da24b426a84d70e7a281c29f84bd137a3bfa29fc16f11f205b449682f513c6) (ReplayFast.packedGroup 6 0x108a29fc17f0a3f3e9433e41c3838a070c11d451b8d021aa41324501845a099227fce9b1d221c140bf832309d615ca25ec67f065b1a9c132c17f032a3d9410f41218632048413284150a020cb425e8c1118ba312c27b84fe897b106c5df84bd179e13dc5e44501865a147c280851b0836317427984c118b1146e5e7845f09e607645e64501882a0c6425e84ff881e2f440558c3317d208ac31044bd82e6105418c841b0cd10cb629f8c0284cb12f42808265097a048427f86bb065914060908c20865b048425e84ff065a099409084bd09fe30640b98640865b0cb460744ff863213745fa8c0117f605d427b84db0e2e1b345fe81c1157a002c76b8bed02ea0c6419c44bd82422fdc25e84ff184213cc2608a4d0783117c1bb89db07823d0a27fc6bb097b138c25e8c1889870cfc191432d98ba310c628857f045a30c2132c4f7183508f633f817e836b11f424283748243308c5fb82650242147c20a841b047a06d4207423d863208f42074121984615545fb8121183230941968c06867300ec000432d86660cdc19186c70e1630740cc8f5484cb169c090cbf70aaa1a5c090423d82e602b45e18bc917761a5401d8616846318b438f41b581562ee2090c661065a12f419c812118a6066419e83230d8e1c2c11e4121983613e42968c1d03320cf42bf869104ca06d4118824b024112f67bd83a10a360cba19ccc6118aa1ba42bf432f9eee0c8a196cc230cc2181c3618339065e0cb421586f317c90cb625e874909862f9405584ff15920cfc1918eeb065913fe26e8730898709342cc85e309850cbe197842b0a021b341928665046613fa280c3190cfe1cfc2808bb90de702ac7fe432f863212f433f873f0a0219943638e85065e0e84372c45f06ed199619284ff045a2f0a19cc35902e60c6438984db12321c6436b86cd097a3cf419184270672197c3328575149e292c23b86e48d870c6462d8fc906f20c9436786cb0d9a1b0c5e946e984662f4a330cc131822303419e83230d961c643308ee68d871a0438c85008cc308cc5df44bd8dae1b3425e45558aaa1b0c330451f8a3e3042361c4dd18323ac47f58ff908960cca35dc1730632136c35ac6cd0d3d1aae23e83168d3f299c19146979782106c6114695845a3eaa2c0c03b0c111556611866109f216042968c0717ee155460d8c1d03320cf4348857f036a099411882cf02411a4619e81871d1e0c8a330cc230b021984603860708362f2460f841b082a05cc18c84f50cd31c4c74a8fdd178608b47d58bd88ccf13d41be89188c43091425d44ff8a0613fc0c086210ae919960b983190e261c5c48c87190d0215d428581808cc30c645fa8bfb17fe05d427a84db0d9a14fc3b643a987521c5a32fc2331781181e0b98c1b0c0e307a320c31909b61b3428d83228c431c6433e4607863213d41be8eee8b8f07440c345818b02169e25f8c188b03301c6118bf7182a08b42aa8c1d0aff066419e8ee08aab106c5e045539866106c5e1453f88362ef228fc41b177d146e19e8c1c89970e3418b44c388be3f240ec838d1e89130622f81d8897f0f0c19a411d81761d3c08e89d8897b0c947e3832e824307c409044bb82ee3e9a24cc3191e5904960b2812485e3059c178410382ca040a239c1611d9511be23c8ebe88d317f43a8441d82ee28aa1ebc1730c310ec61578734875b0c6477941418406050207fc1f701fd0ea618d8a24874f0ab47eb434f80161be218fc31b1e2d023e221808e83670fc41a7406d88f601b20d8c1b3062206c217cc443205d0bd623d86c285e70bb481642ef86363972168c44b1fb509c61468fca849f0a347e6423d867a073e7f384f083830d1c19141b582ea0c6419e81890d1639fc36b86cd0e1e3c541ae831e831b0a24075414386060c4412e414187e2024477c834e827f10ac19641278e4a1a1a091c20503c904860eb8691037d03fe29a855281fb310462883a3189103ee10382e3031a0792072c311061608d2047c2790b5102262e4816902d603ec04780e5020203f404487c302de239c2bf84df1272147c4988067009228d2072c0891332039407d808f120209e422185fd011205bc0af816b0286126407b88e9024e25e410183f101fe253c09081cf08da11ac7d9852312dd048604780fb028603dc0b5890102de23a40078121129103fe07d808f01fe050c07b816b08d210744b940ff82de05ac04780fb028603dc474812712f20fc410187d3093203fc072890104f2110c2fe808909f22a140af823d05e21af4261862512921aac753813f05fa0a94091814112b214bc30d41238246024a0a0c16b011e03ec07b87d301fe03944808279150a0c4c18a800d036a40c430c81830b4e1a9c05f8221049d04fe07280fb011e2404221816f02d6050c07b88e9024e25e41f885fd0932057c2618ea704f208f44a48203027e0b54168809312b2169c0069030824f05ac04780fb028603dc24c80e51202110c2fe808902be09c40a084c30c4a3a9c3b38127129e0bbc0e0896e824f09c40b584f906260c3428c8fb30d6a049a177c16f02d623a426a84d703f6012404a800d00220d5c4b641c184e213e40b5851b0a2e255c2ea8fb28283023c07d814301ee05ac0b788e901ca240413c85fd011205a41f583e512de25c428d894f028207ec4a382d9038109c60b5846d08d63ecc28b896e847b)))) (q (q (ReplayFast.packedGroup 6 0x3c547e38f3e8a1b117c1bc850c900b14e40cc87030d051f7e18d8f8a8eb306640bf47359cc613847304725845612f229cc1990a711c860c9827d031d032609c80c88e2b0c6c5154539848a0622287c1951eca34da064c6350ca201ec4e380c889fb036405c41b7831e064c13e81b687b336540cd8d72878f036c402438d867a2c221c5c059183104fe0158029066e06547a0410b89b63a0438686cd0e2a3a6c287832080b31cd4802838d00b20de41c5810b027e309c61b8bc5158608ac0d180ab02fe2f7429c867a827f401439a838d00b20de41c5810b09c204fc1e3831b067a3cfc36386cf0d9a1c2c34086a909b61d641158bcd1572068c27e43c7958e117c19f83c7200504fe3908c2c821704fc5fc405980060dd41b9872507f20294799830b021601621e3c6c706ee3a147de438d89c63f241c5838d0636138480287df148e30dc61c845f07b20ddc1e3831711e3107c20547df9f920de43908c1c8eb305fc10f8195033208fc0c88c068e43117c286c37707423de209fc31b09c22ffc5fe80ab067a2f5419086c71d223a14497813f1e2a300460283a10eb10f661bb83d9187612ac279854d125e1c84286472580061f7c0328063057e1c92271c0ad09c523be27984ba91d324ac05c47df80060dd4085806289c7138c39a46d386e21f4a18fcf270da60c7a271c4e3012e000c1ba87df1fc508f61eb823c91cf1a047c944fd9d3213f427747498e921324263834d031b025c001818c91230d0c7be8754900b0cfc80f44c58006025c2628083095a056417f830303921232262c097000620141f98395099a13141a681e103ba0d3c798802c831b0d3c0c6802c900b025c0018f3b1e3d131626284cf07a11fde80c83248a7318ac3aa41278a72049c0c347df8906018a3e9c0970e9212a404247c5841208ea3b1c4f31c19143e7cf850e8eb313842f69013121d1d561a181a3200114361ba85c306f214323a8c1951221138e1c784e2823b000c119811c8e93025c741808505d205622e3c5c70a911d0e7a486c88e070cf474d8e910e0605f479f850909dd1cf610781c88e6b00f407b8c168e4b04c402f872480b304c402c872589060dd237fc0e901d61134016448d80c2019424681308df30654770439387260c5a374c03b17dd1b16350821e8d7713d436246978422085c03242b985720722348c2870b7119960b5816f00c1198615882368c5b306c27a8c1e8c430cf418c8f8881ef08e434b80f68b2f1d0c2cb4607867a144e01d83190672186c36c86cf1295132e16d823a838b0e2c26540f781ee138c5fb81c504ae15521e9c30102b907162cc83d303890d2e1a5833288130ad409841c5815602b40e2840a87a7000c199833706461b3c3409029084612240c0839313b1095e814840e838b1bfc204833313fa1884226860717b1048660d84f7184103de09080f70156103c2aa869108920344069825701fb3d5c0ad40f78242138c5fb865f0a260f4c209840b000602b407b81c501fa108c1c9848900d103f60e28599088a111c07e859f04b23ad418582b503d601a435d818e81fb07b4802831901f907160e28eb505320b740c940f78d22055c0f6859901ee108c224866481ef1a440ab85990726122403480f703722f6431681810cfe19f43268e95182a2f04288c21f018602e21e9c5130cbe04842718bf70b32104c2058003015a19a434883d30a22077c33082990612071415a826100d2064435dc379032a0eb2330c69102ae1aec21184450892111c33041df83be064c361c2e70a911aee24385c88a2319a434883d30bda1442316c599135618b45004691898a131c2114669899e134c21146418356064207bc9f1134627d44af89ef01ee0d6c5f845118a8614442e1462d82022fba289c65f0242138c5fb8599200a0c64348851303da19042048555088a111c07ec0fd0cd21b0c3168c45178e311c62186bb187d1b0e5f48bb917d62f9c5f086bb89ee3e6a334cc290c5a2f6a320c1ed0b3219a2289c5990c8210242aa84d3098e111422484471eae144a28ac32917bd144e1e986bb08fa166437f86c3051e17042a4854303be144c28a8299056a019c522819502fe19f474a822118291b0e37485f30cc32f6436186170cc21be4382c9ed1342030448e46f984c20c2413e81310e0a1be44c989a5135e13ac1948c408df3030447f892912421be448a470593ee26ac50189dd0df2258a330c9f31346030448f4641881e198400180ad0c8217042a4854303be144c28a8299056a01a2320c6ff13fa2f64303864113d609fc13082e70dd11bfe25481568c432f644fe86070c82188237cc4eb01ea2fca374c5430a221712348c65f09c62fdc2cc86910812155426984c70892111c1e9859d05e63fac332cbd90cca1b0e4fd89a70182248a35dc55903b6151a348c40f015a1a4436186bb17b1188631089ea8d87137426385f50b423fe42ce46bb93fa055c303824f1fd5198625286608d2307b4334c9f90ccb306c60c83a31841198629684f907a6155c1fc89ff028223da32fc4c109c5185e30b89ab017e249a320c9fd135203145ec462d885631546268c5f067a0e8c19740fd93ee280c4fd80fd067a31142d28c468c4309fc0754617818a030c4854607924a03044d44555881e155420945e385d205722d3cc31045a31722ccc65f17a208ac619455588fa) (q (ReplayFast.packedGroup 6 0xcf43e9851312461d724accd8709c2362a3aec0ad12b2138469a4513867a05dc20d822f06461b3c365864f0d521c6405d821f044215d415782f5058e1d74356851305251f4e49987d312aa0cf4491c1770a251f4e47a850312be248c20d80ab0fa5248e05680ab1245257e4af84e112aa0cf447a8949015a353469b841b1f461c924afc50312be258e0558d0692bf24cc4af803b12aa0cf447a850302ee0c6c19c89490c321b6433f8f1507920e941d181951b86307c4888e2492bf140c4aec0ad1a91255649988f50a062554270895f1b6202b4055841b1a5e2574674495f92aa138449988f50a06388420d80ad0156351c3e9895d807608bc0bb831b0672186430487410d4e191c2ba8573043e02ec05c8249011e3b8c17a4959815a34c24aac5031c3924ce47a817700820c6c4a2833d126613844ac8dab015a106c11789551a59256649984e1128a0cf447a80410456386420d83230afe1b343928dbe92ab0c8c367864f0d52000405d80f981f208824a7c4e11c4124ce28180411c2923d6650833d126605dc28988f4929b138470c48fd998a1384664450382ee23f42818059807601624a3c31b1db91fde3fb8ea08c6718cc33f48058eaa068c315867b07911b1678283c88a07251447e80411266360c11580ab1a06140c01b8c1b128e13cc70b86c5100a36fa362c911200e065411f87030d89251e0bb804106361c3425d8703047e09140ca81911b7d25160208e129267010464f48fd82ee01040568d471a8a0c6c27a837d1db9140e19e817700820c6c24c80590c36140c745822b193d016618d89c480a302b46a0404180a2010402c88fd00662de247ec0ad008234a230fcda109c2368a028c051008235fa028c31b200a0004367805080a7106c27f404d9c9e1384729404180a602ac02088fd009a187c687404d80a60c6c0558041015a23f466a803302e600043678d1b09c2345402689011a2d23f6055804119fe02ac0568053008205cc18d88fd11ee00040198cd291fb02ac0568053008205cc18d8cd90066186447e492781562dca029c059008202ac5b840418082249c6f4404d863638cc0b98327000638dc6a88cab09c200cc08f8e351d2618240dd86311d3605f474c8053009a065459b8379011a0dcc016802907ea11341a64927808202b44998927128a1b5411681730636251c30c84bd1b75251649380ad008205cc18d8e0319363504270822b006625146ff49498a7206644a0c6831d360f22499c0ad008205cc18d8927128224cc30c8947806635024a0ccb7045625024a2c1bb1d1525060b9873503763a2c0198d5e924f010449348f19ade13846b540519f92117c1bc8f590649010602888f10082187e18d88ff0066187c18d8173000223dc658461f88361aca020c8f100a205cc18d822d0082187c47b86d5097a0004019893f815a34da020c051045a23c40b9831b015a24cc32686cd0c3200cc0208c74926708b435384bd0d2a3702020c41b0176010419248f180a2016449f861f126608b436a84bd170901460b9831b1282014430f88f7000200cc47888ff815a34fa478c68b0a7223c40568d4c91e3016427088f111eb02b463a4051928223d4729817300b20c6c2708e4f015a0e0c0dd80511aae00cc7b148f592823884270817300b20c6c05680510456351c01988ff1d15014627081730636000c63e8cc511ea00cc1c181bb0cfe3a4c24c817d0c620cdc19f8050928324fc499861f0d16016429c8941128713845cf494196ce23c611588f0927f01645cc493d8bda172a49dcc99126f08cc6fa49358466395a499c05917211ace019817304661aca498ccfd015234fa497c3831d4524b601980009257320c2708c7e9253191c350492780b22e4a492c2111235248e66d84e119b924861158b6c923f08b425e491d87da06943478738921b1384701490187063cfa47fc1bb1c3923e6116822b194d23d618d8b6b00661862028c19515b6240402848f18cfe12f40c08dc303762e123e9c22b1a0a0cf42bf832319e21b3439246d58d2a3a7c29c465f8b4a10ac12486d480b3016432f46d38fa60dda30fc33d0dae1b3447a450f9f020f22277c31b1e390e2e279861a84630de408e405980b235fc28784e11f920de402c8d851e7e3a446c48d87200a23e202cc50f09c2000c1c580ad01563f2471f80590da6187c7008c9b1bfe153467f8b2703460d0c3aa823109dd187e2708fc906f202ac802833d1e7e1b1c3678e910c561c2c340890d0c3e23c41e481a3165e23e618d892e91e3328c79481a315a5187e3408ca50792068c59840598a1e3f241bc80ad07164014193805911e237a428780ad1f920c9c02c900507160de430f88f1867a3de447c83ab1a950f26115817e87170c9c05688ff07163f2422f800309c238fc1e446d381561b4c1e4c377079223c248ac245032e3e040bf491384f608d2478c8f10389243664c8cfd0eaa2c92485c22b1945143e193850f0716241e1e586e492030234016450f8a1e02b46c28d7f200a0cf447c8d288a1f02b447f850f1bd2187e64d822b200a35043ef867f0e4a05fc0cc8dba8a1f401419e88f711f21a0430f86a91a7e31d4055822b19a605fc10f85390a1d23fe05590051a8e1f7c6f788fd8d4e32841158725043e34141228dc091f300dc38a84990db20de47e28f1491ef0cf436c86cf11eb) (ReplayFast.packedGroup 6 0x166116817306320104118861900b21a9c34a4231806e077e0568d4280b305cc0208619097a36f2026c04d07860164026823103be18ce01d8dec83bf077c0b98755046201346f6423183be08c4026840b9f223052118c231009a0f0e6f884e11be908c60ef804d0c9e37b40ef81730632016401b804d097e0e2c6f941df809a25ea082c3472001013602c804d03be041401d8037046225245e08f91193d08c67098f91183904160ef8173063218643458539020a30747c88231064f253c70e423182e61d54709410582e60c6430c868b0a720004367860d0ca23a4c33181df048a04e41e380c71c3e0ccc19a833707860c8c70984150c9e102c47e8451016204120efc04100a332744a48e08809b0134319804d00b201440ef82311f223c8436284e1064e253427b8e28864f1c9419346c5864e016402881df009a08c47908f9106321b143b0c9931c291b8601d8e14864f01341934231983e1384611404d80b201440ef80f1063202f400184f90462324c1158c071b823e446df803b06fa13d43b086e1162219fc1e48181032a06e40dd8b85009a025c2468029061203aa118c763046224ac7908725128b13d44af492b8ec608c44b68c1a84630c6425f899d04611d8e3b1892b0076327a495c1730eaa327a3b1cf9117811d260d183c88e4b0c6436241df82e60c6401b81390c12183474d81df064e0f240ca84c50c67370c2708dc6864f328c2708ca683bf00dc0b983190c123a6c30681390c9e077c1e48195098a36fc6e084bf064d13163a4818e83bf193c01b8c9f02e60c6425f838b1949014602c804103be1c944a2803b06b203c418c80bd008213e47048051183208ac3b08b29098a2e540dd8e890c660602392c05903be00ec0b98319008218643b1895d0e4a25ba3b1c05903be00ec18c841d0d9e1b8c1be84f50eda0db420a84510815077e0208945063213e449580f1017a01040288c191c0e36f40ef87630d89077e0f083cb1d3a0ddc0ef808b094e05624b7cddd09c2376a4aec983197925164c48e0a92570c6402080511b7a00dc477c1730c321c92307c60f1f191d761e683348a2700ec27a837d128906361be84f500763d1a02cc059015a34fc0c6875d129224aa0c6c04112ba09140b980bd09f2144c1ac837d09ea193c7a3803511de14e44a4868b17762d8c3668f4b031a0c82477cc7d04560c6425d4513808225740b983190a2614e44a48e7f12de1c3a289c04112ba091418c851318fa08ac47784bf1ad9257663c89491ac91d861eb81a30cfe0f22370c6cd0dc21d841904059927e02b402c895d1a91016602c80ad18ea25b469f46c584561b124b6c22b063225b2327c17309ea0df43274059927e02b402c895d89c2353202ccd3f00b225746a2499d845626724aecc75097e25741158319133a29cc1e0499d89e61b124cbc3030391265601d8d488e871d0c192499389ee38924c7c1731f7126368028000931713dc26d498989c2383a4c1c4e1197525f627f860892f701046f5497781ee2d5a4bac319070600c474b497189ea327a4b7c4f509e631ec25f8c80831b2b3419b804d031918e627986391d8925160b98f46924f0c6474b475586fa13d47a3474983a23c3a327c0391e8d182e17181e48c0f01046c0457f806e0e2a2a9cf9117ed0f1e122818a864f00dc30c868b0c3614e42798dc484633e4461040598082350a028c0411939013626684d3072a3f8a020c04d00b20144020831b200a364c6cb84e1015a366c6c78d951a56322420d833d0076182a026c059009a01440208983046213844c38985064e02ac687432792ee08cc498803b02e6106c19e857f06463b8436486cf032a1b7c32786810e2a3a84493811d06f23da468c80ab19e624445ed42318156345a026c975078e05cc02c80510636181c026833d04621384193841b06461b3c19c88fe864f0cf405e817300a20c9c18d897b015a00ec19c860909321b64367862906fe3c54191875517520e841d285530e922d0a118c607009a0cf405e817300a20c9c18d80ad1ab200ec19c860909321b64314837f1e2a1d545d383a1074a2cfc3a48c2e809b05cc028831b009a106c4be803b0d6618543048e97174a192c74d82308c0f05cc02889710c0e32c21e3c059128a0104028896f01e202f40b983270636391c2708e4b1c6232bc119833d08360f1c191832f0d662cec36783a117461c543a48c2a92e702ac672405980a225cc80280411b2602b402c8d2a930f02ac68d4985815634524c1c0ab1a25260616f815892fb02b46ab497b815a356a4bcc0ab19f925de0558c6692eb01446f4497380a225cc0b9805911fd25ce02880411bd9049e2a6812692e302b463b496f815a3552281c0ab19c501462818d7f00a2140c4aa496d89ea1b160bb871709761a04362496b815631924b3c0ab1a1525560558cfe924702ac66b405192462554281805112ce36ec36a8dfc92cf1cd44a489339baa13846eb4051924624cc281817706361c9430c803b00a124364868dfe92cb358c2708d6089db17fc2fe84ec929b253470a495f89e6385a4aac923126613d44aa89490a060c6c11581770e2e12ec340823f07923ba46dd49558a0637f2499c503008237ea491c503193523d60568c7c898b13143a448f18936411a3e9c16302ca02da3aec0ad11e1144e0568d688a07140c47a893312aa))) (q (q (ReplayFast.packedGroup 6 0x3c521dbc1791ae236e411680071eb613fa0b8c57102f237042698d711b8e36e4116852f066236f40b8837907fa36ec19e8f3f10be228c36786910d023eec452417182f214bc1988dbd076e36fc18e81711b7235c411684dd1b760cf444c889b06ba0e8c76d8dc50372155c294452f82f20edc6df831d02e235c46dc822d09ba0fcc1fb85291b7606e40c08edb0cf619fc27b8e850d9a37141de8dbd067a252a1dbc17102f236e46b8822d09ba0e241b98dbb07ee0edc1dc83bb063214a46de8dc503d206e419e884b1db614bc451417189a613240bc8a7d1ae2370c0b88dbf0b9a0dcc19881c51b7a2e140e58dbb03760cf441a45cd82f20fdc1db83b91b7a37146dd854d067a228a0b8c1791b8635c46dc822d02e20c7427a871709b61a0436685cd07e60fdc6dd837d064205fc27488b28b9b05e46e18331129a36f479f8dba8ae305e46dc8d711b8e08b400283f507f6100c1b98dbf063a15c46e184f51db606e40dd8065170915c60bc83fb07ea0dcc6df84011b82371c26e85290a4a06e42e6831d02f235c46dc822d1db6060427b867d1b8a1c6448785711b911aee35d875a929b05e41bc8dbb06e60df46df493f9c0207546dd493183aa37ca07bc03d01ed193e18e864e89df0c744c5417582ea13ba497c31b0c310ce618e833885e317fc178492d86363ec2239c5f908e5248e0568922876317ec1d844e389c2138a495c1791f2d1ba601c86e881ff0f8c07f492980163c2a48bc4f51e71242629f822b193923fe1158ca091d308547a7462785660a620efc5d90b8505de0bb81de846305dc118421f843e242435381b90d9a189a3fbc17900111dde2ec852a8ec7176429347558b9a06e429547258d5a0a4a38fc22f190d1b1618c892c8d6b176429246a3807200c45d1469f806a2dda343c27d04bd198e17685f68c4f3fbc295460f805e00ac303c213035d0f3e2ec83cf133116062ec858a8aff24a410f45138dea10ca15cc1770a25083e10782b88aa723a40bf451f99e209246e4428f84920a3a28ec51f0791144e28d87168a233abc0a585038c4e1dda271c00709bd1316003800109bd0f3e2e182e10bed0e4e1e781e10a8d0a3e66f82451a79077e1228e8c800302ac000418d845e36a2000c18d00020104680418d831a326414780ab03bd0e2e0b981990c1d077e1c58173031a00041c98d1709c2261c20d84c51a263e440ef8bda898b0e2c0c680010726345c27089870466106c4c28173063200ec4be4393831a00041c5817306320e4c6898f91097e2f6c2bf8d188727144c1c5c001031a25ca147c18d000224c20c6c0ab031a00040568cd2831b1314000818d07260a3c20d822b081613fc18c81770b010a3e14784f90002138a147c0ab051e0004683428f831a00ec0bb8754831b13140c680010716138c20d822f12c6140c14784ff08150a3e11786a104420a3c22f8fc90a3a1722271c9670156138468344c5800225aa205c0ab1a0906361c5817700020c6425f840b09e61c5c20e818c881702ac68443938002140a1c5c0010156340a085c319070606ec08541df806e0c643048e910d3d06360558f9114720f02026c319125d00060ef804d015a06346948c8712b2106c1c58001200a0c6419c86cf0d3d0e2e0c6804d190e25646be8245072506361c5818d00010e2e1c5818da00a02b4026818d1a510e2e056804d06320e2a1c9c41b1d9a1ad4353438ba00a34a46c18d7d0aa612fc01b8d890c321a2c1e34231848a3b92064c3c703aa13cc48b8686800300040268d708003077c000804d07162fdc0269005015a0c641c98231083634a46be8037066a08bc30c860d0c2a0e8435380c90c9614421c9c04d12b1000600081de87173e446c14001809a00042a98d82800301340568001006e34a2000c319200a000438f860d009a0e4c1c58139098a065420584e314ce3ca2271c04d1b09102e0268d8887174014056838b1a650e4e25f8d828463013464341df809a181a093c22f097504762798ec481f30e441c940b98466106c0e0405989e6049a026c0f900b2013408e803b017208c20e0c37f0fed04760ef81c101f201640268663023a02e620d83190d6602e208ec40b0c6502e620d823302e60c6400186190002182474b867f0d9e191c1bc8f93064602e408e8195066e036406d84e28cc72f0c7c88cae83bf03e402c804d02e60c6451580370d9e077c11881730632182432386190cfe000c119841b0d663e4c74b8323017206540cb8379066e036408e84e3805e2aca0efc1df0463016464c41df82e60c6407c80370c12191c30c867f0c1a28ac36781390382016402680030466106c7c983230172065419b80d901b613140178b12838301644bd40f991fe0166026856902e60c6402c81c101f21a5435186a71cfe186429c8037006600ec7098f9112ed03e60e0804d00b208b42b481df006e00cc01d89771f2236fc70984bd193e193420d84ff01761a8407c41df809a08b40b983190c32182425e8dc100a6324a0e0c04d03821a543518e7f0a7202b46a341c1927e013402c822d097a1b340568c7508361a7a02cc04100b21a543518e7f0a72382202cc1df00b208b42b48041046200cc01d8dbd172a381c25e84e31c1232743668b2908360702118c0411b7a08b40b983190461194620d8ea08c9f13dc38b42318c3212f20efc04103bd) (ReplayFast.packedGroup 6 0xc6419280dd9d221c32044c01b08fa288c33d833480cf09fc077404f874a3b62026c9450ec1006e0268115009e019c026801b061a0c1414c833106e20222033c0671519013e0278a8900360de44da4067809e006c544831906f226343678f3f1529017619e838e809f29bc01b8a411512013402789a30036017433289030f5e045a027c033146901364308a89009a006c1bc8422809b2a7426b84d100362a2402e8397136626c200dca891f92006c4758a6e8037019c00d816f0eee006c47183190066182431786c50dc605a40af816b02da28845488a55152e0dfc08f804d09ea254449c804f120a105c20c836b03f606f409e813b07ca03720b7c01b00ce00cc0b7837f153a108e4c38a5482df13542688423006605bc0b58a5b1552126408f841b12a623b23bbc4e10eed019e0b7816b00ce28d24d5c33d1259045605681149347002c4d589a2936b0cdc1c749b3800a19924d8c4d709a2137c2708394935f1a0438b4631809e18c4479411582d205ac08a49538092254a4d6c98d0d9d26ae02e8664822b118408a48e391c629824d4ce7f0e1d269e1d086188c5318a430440198032062208bc03d09aa135c08b49a5832e05fa4d1c16f02d6002c03149a180ee18624cfc3130d152676742870e933300f40e3499386263b52033c01b00cd1476115851c9313139c37e44999552296c4c38aa2862b3c544c686d88037262418a830d038e05bc0b58063062a0c340e3800b151200f426a84d706ae126400d498b874a3c524c4c05d1511261e18c841b1305070680281c08d77401435d46c5a00a1b121d4d0050751193e802864e809b40140264975a00a25d2277d00509dd042e802810a928f40144a34985a00a3a2a3efd0050fbd1c5680287149307401474b492fa00a24ba19cd0050671186e802861a861f40141874927a00a3fa2309d0050c251c4680287108c1b40143064609a00a1822479d0051d25185680286148e2f401438b4713a00a1c4a386d0050e19136e80284da8e1f40143874611a00a184230cd0051431073680281cc8a430cfc1c74499930628a21c7d0050931017602e8315061a071a189d0050c3104fe802892680bb0174186831503920e3c548405d89ae13441ac83950a423e6426884d706b20e5c02e837914ee06e4189830d062a0c1409f8a7f145223cc4c1c347152904fe0dc816f02da04fa4becfbf1dcd25ee25785f692ef005456949738f5603aa4b7c0d10f5615524b3c00f1659258e2db87c5888e103a3d5c449081d1db66058c0f074630223a1c15b05fe04c2393c3010e0b0bfc11a46f985ca034c0ab46eb894217e410185311d791b2606981588c8b10fc00984eb0c8a024a34cc35b08d61afc37d845486930ca41a443b586520ed20d2c1a50d1e1d5a310c17904b9185e3d580088b9b0afc0e3457f85c61f122b8c7f90011147e3fa800889970aec11a4427a03a152205bc0b71506294c197c22b14e902de11f8a8314a605940b1857f016d05ce210841080870c6c0cc8173067a3de47f684271e2a0cbc3688e8508e23a6c0bf82a5125a010c26583630e1d132e1f481fd070a1bac34c81be884f3de42848fec884b09ec26543b78c2e1c121d6c56d0e4d0dee14e837a871310142b2437b84de1ada1b4c30b02610cae171820b04750bc622585b2843f05cc31041c186860caa0b8c17909ba05c44af8451129a10544b78dbb05e2160c0e083a107ea0fcc1fb85251b8637042e68dbf0eda0df427a83690d9107060e081791ae236ec4b784d30992253420a83b714fa0dcc0e2838906f22e146e1832503763e3a0e0c2f1129a05c42be821f0b3e09ec4f38179192613742c1894f1b7e36ec20a83b712be114400284631fd634dc6e2803b038213dc5c28fa10e850bc60bc83b705e20dec6de852f02f20bc41bd8dbd076e21946dd896f09a613244af8a7d1d921004201837310c621ac3c28dbf06fa0dfc1d283a302810dee511896e85e305e46dd896f076e0fd442f8dc1067a288c6de421f82f236ec4b783b7144636f410f83f505e2217c19e8dc085e325bc10f83f907ea25340bc8a231b7a36ec2698415076e35c400289671b820a14077833d0df200b210fc17912de288c6de8dbb09a613244a68415076e257c53e8d71000a087c1bc8ec907fe0eb40ca802d0ae1087e0bc8db902e225346e4896f144636f46dd8415076e35c400384dd06e636fc3338dc30a3e10ac213842519e2087c297886310ca1004201837b074621ac1788784843f10542c1821f0a5608fc4f3828501a5147e0b8894d076e137443485830a3e258a0cfc19f02fd25be4af845912be253423e817102f229f420f831692db3c1c0314967800a05e41fa83f9005615c62b88dc086db00d41bf836c92c7279c295495f800e104a4aec2e504bd0ede0bc8db9076e35c2489c2b11225253e2c3859f0576244a365c2b104690ede1158c9282e308e40bc8d711b760edc19b81711b8e36e41168a7d000e21a44a68415088a0c8c36587190ae6168c209847d062e129c439859d0b1e37224a6c007081d147e0bc8db9000e09ec143828510fe034c2cf851e8d23129c209467b894a0c5a1dbc1791b8205e41db83311b7a36e46b88dc7045a08e442f833d1b7515c60bc8d7103622c441a181a3103114be42f8865065221a21dbc1791b7605e41998dbd0742371c19e83b70da2)) (q (ReplayFast.packedGroup 6 0x24b200cc17101b60ccc7088d8d166a065c0a68083011a3a1c11f801901d30cfc70240db966a36346fb8ca9045605c40bc82631a1a091406d885b01d21ea2093cdf71b1a05c41988e11024e14b41d1848b195208ac43280e5084e1cf442781e303aa21ec6128185142e021c40e8283090a025c76044859a9e32a40b98ba1025e047c3ec442781ca05e439381e6824f0cc47088127074a122c01c806b1c56162c003857f03c6034c3b084851ee6109a242cdf71b1a133418e8007195208ac432898d046a1b8c15d82b1090a0dba3b0cdf71b1a0a14432822b1951078e2458d8d02e200140bc82e50196097c13e881d005e078a2bfc00702f2034424380d70a92133e13f82e704bd122e6fb817102f2122a093c1270afd122e1318d0d048a21ea0f1c1971669049e09383311c2237dc0b881790915049e6128e2b0f5e078c09383311c2238ac3d7807d03a2137470284cf0ec2155c1fe8e2706fa0c5a3b0c1711b1a101c1bc83210d8e39fc3b047af8a92151c04580870be61014093c58b02e605ac6fb84cd063a001c2098463081e1eac20f86c9195238b411f81268d8b1334241458b866238442c583a3074a38ac61286c503a23fd404546c582e236343628761830e388a362c4cd063a26a2245c48b04c63434122887f065221da2c5c1790d8a38ac4af84a911761ff439e84870b151cf60b8884f0116075461246c592be05e425384a90a9222ec24387fd0b17098c68680c510f515fe1988e110afe226a266c6c50b16133438fc3331c211336362895f02e6001c19b84cd1c220cd425283f504ae05aa37cc5bb0a491b161b3835d063a253420a89831c091b0e222840e8c7b116426e823b02de155c29285bb0a85162e266857f9c0a133e19e8e22899b3c543688e91099a0d8c1908e04899b24b40b8448b800e05e406880d7090e09fc045825f0d86317a243c00702f203447b680d6890b114408c4483863a186a240c0071ffe0cd2233c179001a003c233447f82f206c21f5c3eb08ee02442ea875f0c7911f60bc800d032e119e0d88812816b02d4059879c88af05e46428c8b159e323c1a3819b103110861a8839d08ae2c0c582833d0841115e0bc839d033635d41a38421914a139c451439d904a209c272881886d7001401587bd0f5a1e842758b0900261de2170c8bf065222920dac6f902b505ce0b981b506d60b821bacd971b6a08bc648436b88421332170cd7d0e3e362a0b9c173036a0b844338c8706ea35fa170c36b08fa0b842e4437586d606d40b984dd082a106c2c58d8a86d7001c240848708210b860b984890f9a121423e887109ba0dac27c82e10a550dae0b984890f9a121443181b5000a0b0441780690a16012c5bf42c1800a072c1598466836b0e740da836b09f205cc24584810582218c1ba81cb105e06ec248439d836a05cc003839d08fe218a1cec173036a21c41b584f9099e1414285886b124a20ba0dac1b5073a05cc26e86c511f106d60da839d04560dac27c848b0582123c5b341b5873a08ac0da848b09020dd464f41b5873a08ac0b984dd193e06d42c588f8873b115c1ce87610916120a1cec57f08ae0e74241c48106ea37b21cec17310c60dac27c84dd10e21414285886b105e08440e482b30b9211f42c588671bd20e746fa445786d613e40b984830afe218c22b8381105e2e4428582c110e1115e27c81cb02e6218c16088710a0a21ac10881c90566115c2e4448386d61ebc241848f17211aae1198b68891f13e40dd838112c1120e3d7836b09f20b0464c86ab09050b06002848f00d2018c160873c89071ebc26e836b02e6001c64c858b046638dc1be88ad016a1f5c24184108f5f05cc26e848b090a32642c589368ec33264119817309ba37d4362c4210b15119e39e806286d70dac23386c5084223e2362c36b08ce3264355c233084237d21b5c4670d560dac47c893a86d705cc26e836a8d57242c6f8446788ce133626784cd000e08ec208446782e6001426e8485090e122423e88630f9a1724170882f0a5601a421242e18566170c17084668d331a6411582331ca51a66664822d1961146616085190cf708440e446658cca08ac49a4665996608b46664467853203c423345df87be0d6c1d945a982f208140f3446782e6218c43882af08ce0a541d382f5105e1d9c26b866b007a04aa2bfc00708fd05ce003847f02e513564bf806c89232e4c1be8b9682e715fc26a817308ae12422bfc17309aa137411c8585050e132a0b9c48102e515ee0228047106d135e26e81cb0a4a08440e344d588fa05ca268c49707be1a62107c00500c6083c0344173800e05cc11c44999c2a0dfc6ff442580962e6a211cb1b16a6091c59e441984ee139c2d444178406024a074c28501d10f0619a8a23094a05aa033c0d101ae112403341ab800e010426f41a9835206ac0b44397891e0b0c098437186e22c04586822f159d0dc61b88b4304662b521b8c22d04562b7a1b5c5df0b150cae1fa8401121d0c5e44c84de8037006c2bf430d80360caa183c01b084903e600d80f8860b006c1e041c5803607120e1c01b0385096e00d8ff28477006c18341bd80363ae20b7c01b1d9105b600d8ed282d7006c18b4169803608ea0afc0011afd04f600d8335094a288c20782570d5504ee2bd844704e216e412a80d2822f096c0c8859f051615ec22385b8822b) (ReplayFast.packedGroup 6 0xfd41de83f710221dfc40c8825059e07d42208011071a17fc2118945045608a473c419d85160d5c0ce881d093620820cec357050e0674432849b10d10676133828d05020a1c14585690b5a1c7c1ab819d0b6205cc249816b0902125c21e887a892f0d5c24d8281051616b42d88173092605ac133828d050e15a438f819d090210f443f448182f20054007839b08a6128424b8481080623b445488a10436170444544818f0e1e6c3c9821b0b821e22229c89b08061e3a1ecc19b048e36ca1cdc3d9032e068c6e6419d897212dc2598007000a05e43d487a70f421ecc25084970f821ee42e085bb0c2e1efc10d82c7053a1b042e983d90ed2067479143578e3e16b42d8828b050e0a041468309062212041cd87a90f4e1e843bc87b307ca0ec43d884530f4607240e3839106ae10f4238c0130f59114e146839b09021ecc3bc83e507621ec414587a1050e1e9c14087a90e3e16b42d8817902f63adc19887ad002620cc42e443d92a61b021d8c28d05161e8414387a705021ea42b48173000a0c241888379076215dc3da8727087a1e8c032817b026a02d45b2443d8bb207221d8c77903fe059c133830906221efc2fd82a908ee0ec43d181c9038e13e401e85d70eca1da43118f2301220b3c0358e7b0f490ec61bc800509ba06e40bd80490a1601942958b7e8737120438f85ad0b6205e4145828705020c24188845307362054409881d0efe0f942b381c7101e0a9475b881b009210f42bb88290762142c5c68ba7048e2eda21ec81302e6207c09a843d016611c43e38a2d0e89159e145839b0902114c38f85b10ace3adc40d45678e3e16c4002830906220de403281c90bb20ec61bc84dd0b010e6e1d8845309021c7c2d8800509ba0a1c140830906220c04007878707363adc03281c90ace15dc2c0c52508020d5a2b3c4dd0b010e6e3c2817309ba05e40e3878102f60f6410d878905321d1c2b3878d07f6180c2c0839a8acf1e040bc83790eee159c3ca85091b5a066c6bb43b188a612041d8449983322c1a1d8c71f0b5a16c414582870502099c1848311076215dc24c88151026207c4a980b315a91266360849912a6254443e80b315b6066456744998d8205cc0bc885b0f0a2194494886707ca07fc5918ad1087a092405880e30f9a197409a862320990ec62b48173000a13740bc86c507f610041b985250392019409a84990d820ec4494886316322e1c58e43b192a621e43c388870f9e220c2bd80af0a0a0ec224cc4dd0a4a204c414881b104a1f1c28284991269254e4a8824712762c3a4a8c17915fa08ac568492990b6204c211824703322c3a229c33109021c7c2d6817905160a1c14084531252227440a877f00220e342118945045624ec5684945966e0cf459c493b8456091c570442382f2108a494c17910b6204c2bf8937071a24b44948b1a925b066458a833d162d22760bc857f126e0e341158adb0fb70664568438d960a0e3458144538e3e0a2c143828110ee206442f857f08a6222c10d86c18d822c02229c28710be0a2c40c871f06120c44180829908a615dc2ec889d03921f6a229c0f110be15a445382a908c6114c450457f801e00543c544818e3e16c4003800505160a1c140828d06120c0424083310afe1eb43d487a70f4224dc10d892d0c2d24de42e890b0d8115fe2d8871f000e0a2c1438281051a0c24188857f0392071c02b805b126e24e62bb840e82530a9c094493789020cc40b9800709ba1494202816b12be12a406987af126e23ac42f852f11c524de19887d50ec2238a49ac0af076115fe18483010afe24b67ab82988aff15fc2318f6f0aee1722494c24716a51b060bc86c0921738f41a183471c5d21765808d9106863652419cb0f048e2bf2360cb1303322cf22bfc5b10e3e12040b9828b050e0a0418481310afe1f543e687c70f9e1f443e48015043605ec580457f82ca16c438f848105160a1c140828d04ce15fc41980af0162216c409886510ba217c417886703f20b1c22083e10aee21c42fd847b0d8112060b9840309020d52419c4571066204c4bb885e9067001c48589051cf601f4067883302f6205440b89290fd120ce41888330fd624a610d80bf124b03d466a490b82f2242c0bd8831106620d40c2821b002a2c4a485c815102e086c64c4905902205ec4164903848a091c63948ed902a005443b48eb815e3192471c1790f3a22b400a8b1716722b5c5828949168d22b640a80c31041218641c832910751f6e41a80b302f6115a3d7c7af10fe02fc40047af8182030c3f9479d9a3e348c1a38aec8ec31f543ee83290fb11cf605980af0fb51c7e2d8800505160a34014802f08061c7c1a6472782e600f40e381350f46012c3ce471f82e60014017802908061206240816a8d8b05cc0b5848106991b0e3d081850f491a1e0c281708b1720c402b87ce8aff0a8415582a713c1140e0bc8686899b051c28185e6891717fc10086b6890b127c25188ce884f267478a41e3863a1c3c74283a906be3c5200cc019000e001420981e307ea0fec20186c5006a00e401d8ba1184a25b46a741e38032049e11d80e9800e1b0a00ccdf71b1a05c465480190d8a00d401c803b174230946a78929032a143c11f82451d0e343200ccb350032309401c80e90e3d006606d8b3506663844074803b1a9e0534243801881d305c409383a101d2))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c143828d08ce05ac1ee83f907ea0fdc268825106e21e1443582a709d2217a153c1ff02f22c6c2b38185108909462bf84710ef1069e1248c96814b05e423e86c080b705b40b9800702f20a041468481014a016c0d386c104a205ac2d7847d01a60f62128c0a502da069c360805b090202cc0bc828705020a34263857106aa0f64198824504a214bc58b41a780b612040b680b302e60014145828705020a34188802f08960bc40b581a70aca17d42d041a78ae205e418883010882079c0d387a710ca21ac4228535030a33e40618868834f05e422081e7034e05c400381850a96214c298869110b1069e0d38d791b32091467541a7834e066473a822d1ca1069e0d38de480b70294240816d016605cc002817905160a1c140828d06220c043d4885b10f6059402d8251005200bc22582f102d60a9c441844103ce211c29a8de51af2069e1168dce80b70a3414087a902ca21ec143885b014a12040b680b302e600140bc828b04ce0c241888301034e00a4017844b05e205ac15388830882079c423805b033214d46c444418bea150a153c58d10f6099c18483110aca14b42fa8549111239ec03e85f9012e1fcc0e382d9106217ac15281f91d75069e140828710b60294220412d840207e441e405b90b6220c423820101fe1cdc39c866b0d1e069c0bd8831038e016c01e858b10f20a9c05784790259160642788bd0a66230a2aac0070aa915c600380d28a9721ec0c2884e896f1b0c3d440a5890205b40b9828d001a119c0b580a5096e1de400983550f5912de240817308ce05ac052800d02da15fc1aac33506a9119e00387c4814b0c44240800d014a119c003902b0a96001c0bc83110602022c0f386910a850aa614e82a91129119e263831109020034052806b08ce05b40598007000a05e41458281051a0c2418085b3073616042c684b70c06005447688a3043615942d6888b0a9214b4454829900fa0b4c2f580f10bae15c2301c06b000e0014184831106021ea43dd821b0aca16b430b852d0f8216c414c82d30bd61e7c07885d78eea19d407945b1800e40aa2d6c17906220c04257808b0b4f14f40f34467801a12040b68173050e0a3418887a708ce00543c2885f014a112c0b5858188961d741aa448189020a34143828b09a211043d3828110b605b400380d310d2030c1ec456782f20c441808e7b03ce01ac2968fac89a300140148403005d120624084d109a602cc19585b289a31204146816d09a602cc2d9856709a215fa2b3c7ad00261de4268c405121d12e600a857f1096101429a88a2896f1ecc00a889a892f1e940078782892737840d18d7889030a34145816d06220c040bc81e70502124c240817089271ea4476800f08061e1a240c6c3030a0054007884b08061e0a128cb13164208b457e416d816609440b685b286af2c2c1ab8b40833b00bc1b8416d82da0a1c145881301660014140828d089600bc0ce42518b5e0a2c0b98005051a0944240802f080605ac2f782810b4112060b682870516204c220c0b306e10d5e1168b5484a30a2c0b68287102602cc002828d00520dc2067c77f000a00a440e87a1102a001c06787e9010a02fc0388aba833b1e8400380d3115a2b8c574822d15e905b6145828d0f420594143881305022054059826706120c44180819d087a20740b6858d06ae100c1fd84010efe206c41282030bfe110441088ad0876120440b821b058e0a7412844818532170407884d110451106412877f103a05e441585430a62079c408808700e6169c60043578f4210f440e8165102a0cc440c844100221dfc20283ff104a206c2ff890b0436205c14c80f109a2118c411416d82da02cc2d9419d82da02cc2d9828102da05cc0b580070d2216820b6c00d05160a343d080070502112c06988ad10320ccc471833f06863482059c173000e0a2c140828d0b6216b40ce816d06ae20543d080b3087a05ac25680cf0f5e20842ca8d0c887b0fe41fa83cd8efe004440c40b385160a341ab87a102da067438f85ad0b6205cc14083cd02d60f741fc80b307ea110440c43cd8f42205400384ad019e1ebc410859515ed02ce1ab828b0efe0a1c409828d0f42067438f84dd04ce0c2418883f707e6209410183b10392071c292803d0aee3bfc059881e8763206c412877f000a1374032880f0a5201242848ab686af05b40ce871f0b5a16c4145828705020a34133830906220d5c1e683dd07f20fd41fb83b10afe10f42bf86c10f0e21dc44181ff088213a4584817b045620c44cc8efe88fb09241228b22879b05cc003816b095a033c1e687a90f3e1edc0628422879b05cc0b584ad0f5e108c1ec800f11da1e1c1aa83cd01490f660bc83d915e1108e0bc83b708460f66571819915c90ede0bc839b076e33841dec1a319ed0ede0cb83d886af05cc003817910b61e9c1ab816b095a033c1db88690b2a33ec677847d15ed0d5e1fc83f507ee15fc42f83bd10d505b60ce871f0b5a16c4145828705020a34133830102da12041fc83f507ee0ec41ab857f10be21ac1de885a890305cc0038fff02d50d5e0ce83f506660d5a1dec4e908450d5e38f830104ce0a341408287051616c42d6819d02da0d5c1d8c19d07e60fe41ee828d07621ec21abc5ad033a0fd41fc871f050215fc21e889d10ed05b60b988150f42204c415816502da12ac80b85f707f2) (q (ReplayFast.packedGroup 6 0x397c1a08e60906722e445b82d913a21dbc3ba875f0cea01b40a387d701e2205e15a829889b305cc1f38ff708f1112e3f5880b100220343fd850b086e1274552844a8563167400385a100b6171416d862101a2113c2dc8569066e0ccc2c6800502f2205c0b481af09b20ac414d82b30eee01a4314847906760f9c3f587c3101605b4025850b067a2ec21f3c3e702c21214239884311ba142c225433b866e0ccc19d843702da20ea23cc47708f21f92314c7fb1172206c431883702c2121416c826f03f218a240bc59d000e168402d85c505b61884068844f000a0cdc2e1817306160a6422e816b0ab616bc1048207005a3f423edc79509ca1e5a3e9c5ff0bfa234a3e5c1790c8e1f2c0d181971ba51f2e0bc838d16891f1617582dd0b890e36496838c8f7312a416f811102b51ec629a8073179d129e2e484a70b891d1616d825e8e4709441ec46bf8fc21d843ea87cb0fb214d42748e64826f04dc3d780c50f51173e3f387cb09461f62225c5fb07ce11dc35f875f0b9d0fbe0b3843707dd0d36225834c8c631c8c47288df00ee2382271c6310e8a321a221c03316e10386271840e811f023c2218efb01c1096618c831484a709641298168845f116c117822d16c91e761428f528ed30e8c18a475d89d22472388c03506fe1c421c3c20705c60e1a0e0c31b038114362868fc88e8b065c0d18c948e83068c34c40d58ee21bdc21940a981aa034c054815a8e731bd432b472780fe05721f7c3ef0d7d1c7e1948071188d1bce194879c8dcb064c0d746d382f206ba368c22b0466346a143c2bd050d1a2643988650fde128c422466b920a05ec3f588431072128e16a84a28cab05ec32343cd80b6001c263840e816302bc0588866819f03641e680ce8ca708540d7464980b6001c4b146478c8e0e341a3833f1b49191e5818d9f033635d2318cadb0fb62b3a317caad156a06647cc8aae8c5317e47a6428d889e0a342db4619867a2baa309c19703322cb22f1c1d517b1124e2bc8493163d15e60cb819916a11356335842e88b72e044908ba8881b17e4166899b06f50a1e1438579046d0f6e16c85e68257135409543c786e6116c0ce43c5806a184a1b2c2331dce06644738740869f0cf47f8432f96522bfc0b88179165a06c41a88199067a20620bbcfeb09be05dc758401f803e3f720e2c17902e22bfc0d88199103105de26e87c51ff105960318a8100c9031e1be8982812f0fd4201808480f30cf430140098156103c04b8337150e0024513816502ce105438f401fa05229e2004c01715160ccc05b80790156005c54580d3003e0cd400b8a8b016e01e405580d7095a1c9c0044079802e2a2c05b816502ce058452f807914f60ccc19a81910326009401388df095a02042f1407982ee28fc5418017151605940b38161048a031c32986551d661a241e38a99097e0cd454783a1007201e20bbc01715160cd400b8a8b1e422a641e28a8f09ee05dc1228a8282ef2a1c18c816502c2031c32a8712812f005c1998a8a802f005c5138a87067e294c541832f0c91005e00b81770742025c0018007015a02ac1ed8a6d146600dc01d8a3f0da62a3a04bc1770742005c0e28a6d012e1d1c547409787420714536834f02ce00d401c8365146628fc04b87930e610d3e0b1816702c211845478035007228cc51f80970e621df4084877a838b05940b38161006600dc01d8a33147e2a3c04b87310efa1de41b9837709521eac0e24177950e2a4c19e8f150da2191c5298a750fa608ac5414017950e005c19e8a92802f0c6c4d6840d1d0a3c5400b8a27016e0d3c547862914662a1c18d83a1074a0e8c51f8a99200e3a0c53d81d10c0602ac52f81771505103618d860c86df0cfc4a5836f08a20c8c20a840c869f005c51380b70de6297c3148a330636059c0b086e5074218643068315085618d419b8a9f00f228fc1a7824f0b3d005e543831b02ca059c19f80168c532a1c18d816302ce18a43188a8e8c53058c0b386090c5e40347e440178c52005a1edc033001202b45364135876a0f6c15a81348c9305940b387d3002e18ac324472782e60ccc5118fcf02d51c7e80580168c630dfc318460b921e1524105860a8daf13d45974427867a109a362c03909ee3fea183c13701ad0bf60fc82a505f9030e13580c301c10ac615883068d8716ec2ce46c1894a0fcc0b546a5888e167a347c22b04c919ae37b87708cbb016c12a859e8c2f25a427846039eb60c8a2fac4f506fa251a2f5c6d70d9a3c547e38320822f045c7ee45d7827a104a208c45f08210fa617683e8890312742404355893a0d522d9c21504fa05a22d7c5ed0a8916b61f78466854f0f84153451180fe0bca0d2c4e7034a1062251c4a300ee14dc28843e387c63a92095c47b055e04aa2c5c2ff061607aa0d3c903034e318a2b8c03b00662e5a12dc2db04b5159e81b8ef90501131e2bb85b882930b2c0a444818b1e179a23ec5770b6911c6254815a88cf01bc0fa8092888302fc13580e2882f0a3422780ec87e3032c1f4c4af02b10ed63528eec86ab16542f342f187d21542153c49b07690a2e0b284430c490a061f8841682db360470581bb172902ce06080e280b7001c02d8fff00b605cc1458281051a05b43d4819d11da02ca0cec44b07ea05aa059c287050205b442d828d01660014145819c82db016c0b680b302e6) (ReplayFast.packedGroup 6 0x35602f87ff101a200424e801b000e02f424380d701a21fb413f844905ae02dc2e2847d1012163c21c84d5090102de0bc87448037001c207801b033a16740038413088e15dc0b984a50cd205aa02fc0071eb5008e291805f0395006e2ce819d050e016c2d0858d02e6001c19a80230b9612c41bb82b705b60a6431080f1017a0344227816b0036152404580b70d12058424283751186216471d82d500ee051c336867501aa20ac13780fb0a32210c3358a3d05f903ee13788c310b201dc16a8549058203ec1148c0081ab152416d816903de096c2d9884305820a9452882cd180102de045854905b6188405e816906ee0cd44018801101a1ff43f784950fda02dc71d82d70a6e1fa412d85b304261fac403877d054a059c03986eb044e300200dc17900360c34042890f03d102de3fe880d07ba07bc0bc854901161fb416b85370bce1dcc3118733016e1df403980931802065c60740b7842e0cac1f6880680470cd42ce819d050e16842c68007000a16fc01182c506060b8c2a4808b016e147c400880d0ffa1fbc3f6849d0a6e03543f481f3081a005c55340d580b61b4a05bc05b02f206bc24281610a920a1c05b8897118621cc415885903e601dc521837b0cda052407880f5072e1f9a05bc1610bf20f6c3b580b701aa07e2166c2270d6d07e64228811069a08040fc88530a3220b206ac0770a6e308205bc88d10ca207442781f306f5008e0ce85bf0b3a0a1c02d85a10b1a05e431080bd004602dc0b0848501aa0b342fc82d907b61dd43b58675029601ac30581e90b9e1a24161816903de0d34251888d06f620721a6c84906f62042166c58d112e230c43987e710560b2c14e82c304de03ec28c830d10b2022c335807717ed03ee461816102f2243c46b848b0cda052c035807703d2216206ac0b7033a167402d85a101aa230c3f382c302d216cc103890f0582216404580771841035624285a100b6188405e858d06ea0b641ed80f10eea19d40a5806b01f60e5c2e740b78b3a0674143805b0b42163400380050a3e200440687c30ffa1fbc166849d0586179c0b4876b016e1fa42d982070426243c04582c10fda1df40398c20816f07bc2fc82cd016e0dea011c0070b42167402d862101a202f40ce85bf0b1a001406a834d070612741f080230b1a05e416c83db01ea1dd444686750946052c424806b0c1607a21f0c58d017a0e0c24e80d5000e03442ce85a1000a0dd4011c51f059a179c3b986230ffa05e47e88f71001a008c3f4877d010a0f940ff860b03d2024c03987ec869b067440685bf112e03d416582a10b42167402d8621017a233c24f82b1828e19bc357829281ab0354467880d112e230c454849f059603d41948437028e10cc37b867081ab0ac41c180d511160d343fc43839002223c1a6c0f506e903560038005086e0d3428f87fd059a0ca406a85e6869b10dc1ba83db01ea1dc444686f7065210ca0cec59d00b616842c68173000e17142e182db0c4202f4068844f033a1b0419a8383021a0d3415883e707c2229c466880b118210dc19480d507b50f9e3e187dd05621d843ea83db086e0352086c10d102d0ac625982b087c30e0c0b985c30b3a001c2d0805b0b8a0b6c31080d1089e067436083350b1a11ec1a683e1056312d424e84a10562227a1f0c59d0b8a170c2d082db000e016c31080d1089e06740b986c1066a0d3423d8163070617e405e858d07c20f6c3b7875f00da15a42dc43e190021ff415987f8869b0fec1a6438382e6170c2ce80070b42016c2e282db0c420344227819d0d8202f42c688cf101a2374461849f02c217ec1c18299056a1f9c23d82b311520fec11d42b3886e0ca41f082b2870717ec0b986c111861174086816f02d61f9c45483dd08f610dc19482b38a261af20cec5a10b3a016c2e282db0c4202f42e1858d03860674185829901e204341c182b306ea210c3f383a711b90e0e3fd88b906eb121416c84cc8683142428588d4867719941ba42d182f22094451883d0caa21aa0cec5a10b8a0b6c0ce852d02f2079c2ce805b09ba170c0e1852b000e1884068844f000a08ec0d785611fa20b041fa83f900590b062c08f870a6e14d446b42b191761ff4461843708e5067626e859d00b617142e185a105b6070c2958621017a001415882d108c60a6415a80690b8a168416d85c308c60a6418584590b3a001c02d862101a2113c11d80bd0b1a05cc0028179035e3f4416081e7065600b4041819d06820cec3f6878300e2213a19dc33b00de01cc3fe434198ae2d7c1c18c3a86771df43cd84a308a50cae04683f90806114c3fc88a90946212a160c0050656408c16042d180b6137418b87fb106e22dc24282ad106615a416886610c510ace3f5880b074e1f0a158c341056615a415884dd0b3a016c2e285c30b420b6c0e1852b000e1884068844f0b1a05cc002817908c63f7411d82990afa3fdc1ee830b053601a42b081af0c520cec23c83e70fd6202c3f487c30fde201c025817b09d21a4a1a0c59d00b617142d082db000e1884068844f0aa90ac6158859d00b617142d082db000e1884068844f056616e2160c17302f216bc48781e5094a0efc0b542b38b3a016c2e285c30b420b6c0e18621017a16341a041c38c4e0acc08684d703860b021a0c569066e0ccc2e185c50eee112c242883309b210dc466883b0a16))) (q (q (ReplayFast.packedGroup 6 0x2de09b87af0f3d023e02b801b02e6001c0028179016e0c44133805b04fa09ec13f80d104c616342f785ed02d603a40178565011e030e08080c28207065c1de41018c2605c2063c7ed01821e92061c0bf018e030440480c3100d031e3de87bb0187139c6c240bf82f20f64670819b19d1023e3f487a10182338c3d08813104e1374047839d088a162440f86d10ade31c2047cd150456023a05bc01b05ce05cc003817904ba097c06885ef017d015e00d8173000e05e402b80d701a20b9c13f825f0bde02dc05fc7ab02d502de05b817102f206c4410861315fe066c6c240b7803605e4003805701ae0b9c068827f04be17b402f8851016e03ec0638170816f006c003805701ae0b9c0bc80d104fe097c2f6805f10a2166c46580bd1002137405f888f018603c407a87dd072e2334265894f016d030e0b882d5018621a411a82bb04720a6c15e87dd0ad20a4c46684fb00d9030e16a85fd02c209cc14e82930d621ab433a86b703a6051205fc8cb09ba16f448988cd0b0e02de434856d11f2362a02fc1790186079a02bc8010036015c05f85f10c4221fc2cf80b700bd03ee04e8082818f24c460a40c3814200140bc81e9040e025c016405f99fa02fc02b801b0be2188443f805f111e200410d8869018603d426587dc818702fc02b801b0be2188402f888f10fe086c434800719a6132c08940bf82f2098c43f80c7119602fc0618171048e3432061c0c7119633f405fc17904c6030a05bc0bf016d031e0bc826310fe015c02f888f1002006c003810301f616ec463811b018e040414740fb8b4605e4131887f111e1374466812510d2161c10d856d01f50496466880102f2098c43f80bf0f6e168c447800709ba1e7426588c50b0a044c3ee856b01ea0a3c6ad410380ae017c44788010036001c09285bb020605242658113124a1f720a4c8cd0b4613740c68868820705e4131887f111e2004003821b10d2132c08987dd01ea040a092c17904c621fc4478801000e231c08d80c70202040e668824719bd015e400805f111e0b2c00d800506020c44184805b119605243db810310d209ec141887f0f5e167c410819d024a0a8414f87dd1076071c02b8029084506760bc81f3040221442d388c8824b17f41db8124820705243db805b119617f418883011002017c44782cb003605e414e819d04c609f42c685ed1042079c42881f30206139c27588c92012227a0cec22502921edc02d88cb00be223c00d84dd10fe1ebc2cf821b018e16ec466818d8b0e406a0a4c05b1196017c447801b09ba05e413f828510fe167c434821b018e16ec46685870ada346c07dcdd1049a396a063c88f1002001c0bc88c7023604046ae8cd5049a34e2061c7af016f093c3db405f803600fe2e0895e8037017c06388cf05b2030c01f84850036001c0bc8171048e21fc13180bd01a209fc05b825f0b96223c17f80fb10d20a7415880f101ea2a843ee40fb82f209fc382825e818f05e400d80fb000e098c068827f04be0c0c17f82c5016e172c2e284870186017c0b08f57081e1eac23e818d0bfa163c44b88590292160c2ec80c703922a8414e827310861f9c0f880f50e4a1ada0a4c01b02f203ec0a48262831b006c003840f01f605e413180d104fe02dc2e287ab08fa172c12f82ff00be224c0a48007081e10547fe8f570bb22a843f180f51a8a35246a086671a5103ee01f80c302e2091c02f801b02e6001c06b80f301d6016c4a684470b6a11f42be85c510b63d5c4b98409026e1ea447587ce81ab0354115822d197903560c68c8c818f21cc2c7886e807f030c01f80d501f6031c0a4c00712dd031e00d80c3007e035407d800701a2035c13f80b70b8a0c6c2ec8df11eae3ff42078d3f1bda10546f48633018d03ee2158cfc81ab00fc061805f003605e406a826301e603ac146813719f903ce2c78593111103ae46d85951109035600d800701a900fe061801b000e00fc07580d581ae034413f80b70b9603546f540eb919e05e4131887f0b2201d4465833300b6181203ac1791a2209346e5403f800e3ff446780c300be006c003803f00ea1eac068407582f2098c43f85911196113c3db80bf19f900fe03a801b090e33f400d817900ea121c131887f007e39ec02f80bf01d61eda03ac03f00be214460a807500be2684428403f81f601ac02f88cf05b2030c242801b02f218cc079866f0ce619d435786230eea17a42968149090e098c43f8591119600fc0f382dd0f8a223c1438291053a21a201fc209040a082c3c8883b119200fc50a414980be233c16c848500d603cc33a87750bd214b433786fb02e6022c041885107f214cc0b588c9094a085c79585c3118e145c457846b06c2115207dc0fb134e022a07dc0c3003605e4243826310fe05c41268cfc81ab0ccc22681488187006c00cc00700323ff470d405f803605e4400880d01aa098c3f982d30b2a0d543b8865b01f6067402f879f0f5e10ec13580c301c633ec677819704561fa43f782830d95017e00d880d00be1ffc06a819d100205e413187f30b2a1e743f78d0d100205e413187f30b2a09146bd822b034d0676400817904c61fcc2ca8df681f72004406801b02f2035413187f30b2a017c3ff8007000a171428f80fb0f5e1e7c3ce87ef043637da0a4c173078103ee00380050a3e05e413187f31a3a086c3f785830471) (ReplayFast.packedGroup 6 0x5a421b800d00420a6c3d9844104d60872038c0b3010601dc03882130dc901c603887ed00e61df203bc17917be2f5c5f383290746178c5f0884b07f60dca038c07700e21e0a04bc0470032023c02b8a23003617b42cd80270be2017c04b824f09a1025e20b809708060fe405f88190de6207204bc1790142025c1fa83fb03d20dcc05280c3018a030400784970f1e14d43ca40c182f22b9457680c115dd03160bc84b70c622f5a061c17919f233ac0cb8af2814b05e40f487e90efe209440e88110a6a01c45f340a18e461e843bf881900222bc430c8aec80bf05e41fb83fd080a1004059837300be105c05080a504a22b945768aef15e603061d1854a814b033c3d040a180b6029202fc05b02f2194c0424027803600642cd85ed0be2016c023808f1446015c0bc80b7082e003402f80fb0142009c010865301821fb43fc877d100e10dc06187fd0a6a0ca40398c42818717fc0fa816707ba001c002817907e607b43fd89db0b761704405851f08ee141415185d50eca1d9c31187330c4a024c178842907a903061ee8161093e0314423888310ee1e1c2ff843700de16b431d86230dda1c04060887b07e607b443c89db08ee16ec44340c18a6a0a9a050c0fb001a0f740028149010a0284062884711060304016887707f210dc274887b06921b6c07f40c182f2100c1fa83fb0f0e21ec1b9806f0a6a159c3b68199180102863f986870fd902160028405080200b200cc047011e288c02b801b02f2021400c80a10be217b42cf81e90c4209f413f80c709a2050c06087e901860fdc20284010ffa09443be87f9065201cc562414389a205e43d080c307ee101420087b304a20dac3d68329125a2d1a050c019010a011c03a808f1446134c02b801b02f2098c05b80a1051203b401380210286031443b878702960fdc38f887a829721dc442888309ca388a0a1c1790fe620243fc80a5100e13940a18de2814b05e432940a182f2098c0a480a5001a02843f9880904da10e40a587ed030a07cc0d28de3100e13ac20087f8829709b40bc82eb03d2079429e81ef100e139c0d28143848a3952050c00d02f2031444284390286028442382eb03d2079480b852d0a7a082443d88830f0e139c038856681430034264800503a2052c14d80a10bee0c0c812888309ce388a050c0050be605a42ad80a10a8e0fd4016414b83e60b5413b85fd02c20f7430e8f230c461d5c23384190f0e1014441414382c21324180831106120a1473d85f710b6050c42340a582f2098c0a484d3099203b4180831106120a1473d85f7014a05840628847110a216c0a1c2d5028620c40bd8d8c82870f7426e81c7039213e41c885570a4a220c2de8469053a21d2052c1790fe61fb405281851af6068c6f14019808e01d404784c90036020c17581431fd600620a4c815018a1fa2042c04700ea023c264801b02f2052404b808305d6050c7f583bf0a7a021404e8d27017e06c41ce4149808e01d400d817902920bac0f481e51fd61504103820919de33ec5f58d2703321fa440e80710efd052602380751a1a011c047801b0be217b42cf862104fa09fc26880bf102205c42f18d08828705e42fb81e70286167a041c08307f2022a023c007008e104a0a3c049024f004c31740e5887210dc45240d78d7e1f1a023c01b0b8216ec00380d702f20b9c068827f04be166c2f680bd00ea023c02b8f571ffa3f740238127028e1f0c3f28161093e1f8c2fe84d309920f740028179085e1bd43a58fd50d7a1f3423b8a7101ca1f5c0b783ff1f29051e26e894f0cd1049e0b98005087210dc3f188a508060fec0b2812e808f02f451183dd024e011c24f80f50596051c33786710ebe1bdc217843911b201b42b48668808f058c1ee8809101617f421c847b208e126c3fe83f307ee0fd41fc81ed0ff6201c3fc877d00d6141427280471f05049e0b187f51126225424f85fd087211ec82340758036001c0bc858d00ea035c26780d080eb16340478a2300ae006c003817904c63d5c209840f0b82049c05b842b0292052c03a8d530fe621d407a87ce829709243f988750f9e03d46a1414995420c247a941278b1a049c0b8824719f9051626e83f307ee1492093c17904c61fcc43a812710f6405c1fc88470f0e020c09bc06f17b1049e3f982cb02f204dc5ec8077024d04de3f9849f00d6025c0a588770ce210dc19486f70859049e03888470f0e0bac080c20903c9023e003808f0f56001c00d8173020104962b5871a816705e40f381e904120212047c08f000e006c0b980b30c9217bc0b586a5081d040e00281790c1d02ce02b808f016e001c06b81790b3e040c05981b1102a209c2c98d0c816705c4047859f00ae02dc00380d71a1a02cc089c007024e104a059c08f020602cc02b80b7000e035c00d800509ba05e4199802f0056084c0d7828302263454209840f0b7610542c38d1b06ca319a089c2470fe61ea4442887710b608ac11686fd09ca220c1c4853d0a76211c045887b00ee1452059c00d0b3e015c05b800701ae006c26e817919de339467482470fe61ea44428815093e10ec13c80b30b4a195c676866d0226084c0d782830b0e046e2dd841282271fcc0bc87872066211c1759017040e02140f24103811e015c05b800701ae00140ca80bf005e001c00d817301d20406348816a817f05e41ec8103017d)) (q (ReplayFast.packedGroup 6 0x1e643bd87810a0a1092054d01d08ca07b204cc0270b3e016c037858d00320bb426484dd01320ffc292811905e602a405e8021104a208440d881d10321f1c2ff849b08f2058c159402182f2084c01081ac8233288c04f809d01363b040e580908133006451182ed004e17b40378099018503fe41a849b07dd03e63e4876102d9026600284dd02f2079c0f485a9040e02642938090818f0bcc07780a8818b233442080b7114d01be01385ed00320bb41fb840500de030a060c40507ee021c00283fd09ba10041b98a230d2e08442ae8215017e021404880c5106a0c5c44d80c110950316009832f0f9502962758b2c81232084407881d016e2062037c1790416079a02bc2ed02f20c4412a81e7010e0bca013c01905da13243318057018a0064013806b00bd009e013805b0122234c03783090622132400c86630a5a029441f81c9038e13e401e8140814b009c02d809111a601bc00c82ed0992198c02b852d018e22d405283fb206e229407c83ed0739031e0248509028102460378167004e016c3e9801905da1324331805706120c4426983dd02e6001c00280c70e6e1ccc321809106f203fc03583bf080e046421c8f57082618f42dd81c900ca04cc23c8701093620e445e80491429046618483111192285401e8049038e20ea07fc05f00310246063806f004e006417684c90cc6015c1848311000e13740528091106e072408d852481231cdc321872d0dda14b41ee83f307f6151c73d806b012203e409b882081f300140bc80fe81230c2418881ff0122024c01e8013038e20d2052c72f0ebe1cdc321806f00320bb4264866300ae0294013830914460f7400384dd037207ec07c83f307f6151c73d806b012200f402281190236149a09bc81d054e206208cc01902e617840b6876102662974080c1070b9103e60dc8173000a137445980650a52178445b8507055a0bd42ea87d708da297445840c780de00642648663014a009c18483110a5a05cc06388c9206e06cc27284f9113e07242f083fb10760d0445740c780de006417684c90cc6015c052802706120c4429684d3018e040408c81c9038e13e407c81b31165046641e8837206e0fec272883482030c2429683dd02e607ec080903703663f4c27284f90bc222dc1fd88a682030f74002817911660fcc1fd8547117a228c73d832900d6191441280ff851203ee01581b0818f01bc013801905da13243318057014a0c2429680c701f60de4184831102e603fc0d9850509f207242f0884081ff0c2418884dd107a234437c81c881f70de40b9800509ba06e402480650a521784067c3411735031e0038f34811f20f4282884080df009c02d87d300320bb4264866300ae029418483110a5a134c1ee84dd0f221e543cb8439018e1e040e481c709f203e4292878d0b761e4c24a846b011e1cdc17887090a9e0bec3c184e51cf6405c229806b00dd023e02d879708721f4c1ee862505160bdc3bc827f0512023c3bf40c780b61e5c3ca83090a5a0f740b984dd037207f406387990bc213e4294855107e60fec39685470f1e1e2c3768e7b00d60a9a063c507055a3f4c397875f0ba215b411c878480af101402b40c587ee40d4061c08700bd0306024807309222d7205fc7910f021e3c3c580b7865205b2052c00702360292059c43909ce16ac3a99036814b009c02d84c900320bb400384dd0b0e09ec14280a19eae1b2203bc77b02561e6202bc3f900ae01f42a34075800e16f42dd811880e321c4431882f074e1f32013c019004e017e7ab901c808f080c0c28269008d015e0bc83f90202151a023c0130eb9009e26985b7004e05e400c82ed04be1324331852d14460f7403583bf008e06bc0b4829b00ae40d403e805f10fe232c41088c90f2209b40ce84e700ea059c052405f8fa60f740bc805f00ee221445f88d30f2e09a424d820102ce01c405080a59d56159c121839a8143059c1008269117e0f7427488a507f622d404b861d049605c204bc6230dde1ccc04883b3070206ca038c07102e2059c10082690332066c6ce828104823f02038c17900e101de1ee808f00ee21ec04b88bc811f09dc0bc87870f2a164c27382011556378c7788e5480ef0f7403b83fb011e21dc45180978b2601d2047c1ff0652191203ac17900e901de0bc807710f2023c459407782ce126c21c83dd00de025c2dd80a10b26220c03b8886814310e4823842f08ee1bd446a874b0831025e0bc888111a2023e2c9807589ce01c66f18db3032e159a02fc7d307ba2054413881d104a1dfc21c85930936059c02f83fb103601dc414806f0b76208a037c5df08d63c4202fc819073a0ca47344057877e021c2028546808f0efc0234027899200641768026808f077404f8086804f02f47ab815880371f443e687cf0ec2086c721401982f2015c03a80470032006c1318d0d049e02da00dc01900b6011c0478a2300ae006c0bc85f10bda166c013805f012e01c40378083840e079a037c3f907ea0fcc1ee84dd010607b44ed85bb0b82149403788070ff6202c2828d0680df0284052806f026e2122037c49f02c22f64037884b109a215c21b82a300ed029609b88528143127c0b0878d0f161e643c4843705461e5403bc4770bfe14147c285d480e302cc04180710ffa213c45e85ff03ee01dc09b878e80ef21ec42782cf02c2023410984531d86) (ReplayFast.packedGroup 6 0xa24372820d00ca14a4072816d00863812072c843107a14cc41640cf9e3605f204bc17905ca3daa041c08301d6232a03bce591b6e39ac667822b0a5d00861fc8093058201dc144802080ef100c02b80771c3d015e2ce8096801f009c2ce8a230032003c20183f90a86015c26880930582023404bc82b104e20841ce858f1ced024e0bc82e91e4902360bc8493084236ba02bc4c9000e05e402b82130362011c06986e5013a0f4a007c0270b3a132400c8007000a003c02b80d308fe00ac1fa8543008e024c0ae830106061b92041c0f3119e164443f405785ca140a023c17905d2020a007c0270b3a288c1ee84d100ae0fd41fd854306e60234007882b0efe2094410881d10361274101858f0a6217947358e710ee60e9404b400f804e134402b83f5011a16740bc804711ae23243ca87bb0b1e003c4b38b0f03322c8a023c02709a2015c1fa808d0a860cdc2ce84e701ca259c3e08047019e1eca072c79b0f22114c2c780cf8a6239da046c54311b6234c3cb87bd104e22fc00785310135015e2688027007e015c03bc06f11a613a4452406f89ce13ac4514057804e134401f82511659011e3db87c10b1e1ef201fc59d1056209c3bf88210f420e7440c858f00222d4a013c01902e605e417680270b1a17b4037803f0b36015c7ab83e9203a0fc405e865d01ca02341d0804700ed027e0bc8b4d09322c6204dc179161615e458f40478742134451183dd02e6137420183ff0136027c03e83730266173415d82c30a520b442c38119016e080406783a1008e14bc59583a306ad03960bc83870c0e024e0028179010e0fd407d408d820201ac1ee84d1011a03940438093104e1dfc412843d04063bf2072c17302f201b2049c06b14460f740bc808707ea15fc049878b0c8e01ac1ee8179010e0fd42bf80930f161f6c3098b1a812709d40ff80931dfa18fc465865b01ca038a080c00502f21edc3de87bb0f6610e41fa83f900561de40d882030f420dac12882770c26069207fc3f301df10f41d8408d811a0fe422988bf103a005405240cf802a12e445284e71f5d02de3db87ad016e1e8a062c17903d2138c3bf882510221ec440e40a982f206c426e852900962e6c06184e301521f2441780af0f4502a61b980a9172e14241ad88bc81872094284880e80af0314013803f0bda00641768a23019e0fd41a880570c42032c26883870185012e02f804b0f91033e07780c5004e00fc2cd806f0b1a00641768007000a13740bc8f571ffa104c1f4901d07e216ec2e0865d00d600ac0d880c70ad2161c4f385270732033c45a881b0fae226445b8277087e1cea077c0c5004e17b400c82ed000a018403185a907e6030a062c4dd004e00fc2cd895f0b7600642c685ed00de03142c380c789a61552062c3ff07f20dcc26e8525009a288c20182ef0fa608fc17683dd02f2089413d820f0c4203140e580bd019603e4081816308f606c404880c7113e229444d843911e1031e25d8936815322c446885091735017e02f80450151017e3bd80490fad00fe01f85bb12bd011e5a58b490a9a2d1a01fc0270bda0064176803f008e407402f8173018e026c09740c782e6001404c8065025d02660b9817907e601de043806d86d2079a02fc019008e05cc7f040478212040201fc0270b3e016c03785ed0b1a00641768a2309a6001c002803f0132011c02f85a9039600f4031840307f2026c35f82f30b72058c05e856900da233446a88b71182229c2ff84790235017e00c80270bda01bc2cf803f008e0264002806900be0fd41fc8077011e15ec054c04b0f19023e0ca8005005a137404a808f0c6e049c3c6408f8682023a04ac179171a2dfc0cb8ab680ef0654002802d09ba01a43bd87c90fae051c3ea405f800a006401385ed00de167c01f804700d20264511837300be0cdc201814300ee1dec3e487d90fca05b402482ad172e0e9409b407786e6050c0028069009605241b9814300960014034807702da2e5c1d3850b06361b843b48bb480ef0dcc0a1800500d202a43c0404b8af6012c3c0405f8032009c2f6806f0b3e00fc023840700ee027402f4077800e0064013859f00b6134c17684c901de0282036c2ed09a6132409580f1203a1b2404e80ee808f02640ca805b1446134c1ee800507e60fec1ff802d0b7215a4023812d00c202fc07c80c50bf611ec03687650ebe188c03b8045012a03bc1284077907603fc41c404785da16a40e580870d7e00f480e80f1025601dc46a88c1114e221c42b8535008d02660ca805b05da134c264800509ba0514292852707f60ffc2d48087005a031a01fc03f0131046e24d82b2818b072c06288c08133009c2cf806f0bda00645118173000a13742e4809908060fd41fd83c70a4a018c0a1811b0153137429281cb02821f243ec816d06820124054414189ba14940e5857b0282052642088c102da0d04054414189ba14940e58179028201ac0f4901d01e20e9c41c80731059050e26e8525000a018c0e5878d116622ac45b87d712c2141c2bd816d01532e5c1d18bb48133172403780270bda288c00c800501320fcc1fc814500c6072c054806b019e1e3445988b70fae2584283857b1735033e00280630396046c06787c912ae1f940248136819f072c2bd8141019e21020a0c1cb0af60abc09b883d0a0a2e6a09bc1fb06820faa08dc1cb0f2a)))) (q (q (ReplayFast.packedGroup 6 0x1974017891b05a2015c2dd85f706ee14b42a3839500fa019405480bf012222d405988ae80af0c4402d891b066a0c040bc901503ce0b040468056809312a425785ca808b00641848f571ebe009413d80130622072400781730bc2008c25383e9203a05ac32e835312360112023c4750249011600281790a8e01f4014802b06760dc47db825109c61114016c0b50e7a1ed2015c00500c220bc3e6881310d621c43c280450a0e0252012c05b06120c44180800f0032001c0bc859f01a6009425684a9095e172c041829902a607947fa8d0d0ac60b0473b8e591bce36dc4a48cce804b006418080070141004e1808019000e09f40698013004a12b43934025800a0c2418881c90032003c009802500d205cc01584a906ee0e52015c00506120c440e48019001e001c009802500d209f418081730d921d1c1ca402580b609f42cf828306220c0405380a3004a01f403f891b0a8e25ec013c5470666167c04182c100ed004e0028007050609f4069805b0b3e065418483110392003c00c817900c20084025801301062eac5c18b8f16ea2dbc122851c804305cc1cf401389ba0fa4078807500e2161c117845b0d562dea007c01902e6001c00284c9004e003c1fb83fd080a1004010802d00260c0418480230cf617840328099009600ac2d980a0805700140158a230091004e0078405000a1004016802b008e00841fe83f7004e288c00c8ec1018e017c28c806500260264048857f00962ac202fc00f008e10140028401005a00ac760802107fa0fdc0138a23003217142e182df021a070c031804b0093004c048857f156100b6016800f000e05e42078653010a298a023c20b018100b6010800f080210141fe83f7004e288c00c8173000a05e4188830900b609fc14481c90b3a020c03280910046178404c804b17062e3c0cc8bb280470c2418085c50b86044414c4021801e0fdc20284c9003205e42ae855700420c040f3808701f90086013800f00320fdc20285570046176401082710b3a025c041800507fa146403285dd0aba0dcc26981790ca605a404282df05d203b42e580871c56053c2288a4900962ebc1878b6080430064013800f07ee10142ab80210047171416f8048804305e400784050aae15741fb84c90032001c011830103ce021c0104023801e10142ee855d07ee132400c800702d20b9417480d3010e3d5c0ab40219eae06d2009c0b70f65003e01180270032003c010801301260fe416083ff0806016c26e81790b8a170c29287b902320274249809b1af2066c6d740138032009c007802100b6134c00281790b6e16e42d082e50c42032c0238013004617142e18049021a070c1fa80630096040c04781b101de1e82011c4d3079a003a009c019004e134c007805b005a16e402385b70b420b9431080cb0042288c0bc83f307f6040c0d88049050e131c2ed816900be0814011808701ae031405887ad0ef21e84009838c80bf00140bc81b105a208640f4814d091a0e5c04880f909c613a405887ac809305e42e285c302221ee47af80870616079a023c4dd0102011c3b1402d8032009c007805b09a61374024802d008e149c2ec85b8808f148c2e285c305be0444313402d80920fcc00c8027001e0084002802d008e018402f85a90582387a02fc2ff132d011e1f98027099200640b9806f008e021c3a140478032009c037800f004205cc0bc82e900d900b602483fb07e60064013800f0042016c51184d3000a072c05f805f00e60ba4023802d012216dc2dc85a10132188407c80cb008a0944421883d107214c45a840738032288c013800f004201241f983fb00be072c05f84c902e6021c039804501f201bc09982ff02b501ce1608843107620f441c8835105a1274101886100e60f8a02fc05f008e0b045ce405f839600140bc802d01222df455a819717150126013800f00b6134c02485a10b6d012e02f804b106d02660b9806f0266176c15a85c48093003c02d802709a600640b98005009216e404081cb00c60afc03781308103137435a406f8212041c2e54049801e016c00c82e50c42009c0108173000e13740bc8529009201bc043814d03ce0c2c75a85c512721782037c01905ca132407e404980320b94013800f0042288c264804903da3e740ad40498032003c02d82e50c42032c1dd800507ea00ac26e852900ca05e40d8804904a201bc04f402180b6288c26984c9000a13740bc85450a860efc1dc82e907e60fd41fc81e5024605740328529040e00b42db85a101960124128809f004201be5848ab5091e2d3a010c25102f200841c688a280930fd400283f9005a03fc3d0402184a213a40e2400f804e132400c800f0a8a150c1df8f571ee5003e01380190b3a003c04b8083000a13740108e2b01020b0417485a900de0fec1b980650a5201246d98bb31cde123c739404989ba14a400280651c4e15343ca88b3107a0124248406f8032009c2ce800f012e020c0108e2b01020b0402382e902f2079c18885a903d2134c0028407005a03b4743809901ca388c1ce806f11b614c446940e5800a01843ec878f113622fc45e8839008a13945d940818b3a025c04180211c56288c0bc83a107e60fd4072808103d10396041859d02f203946f18dd91bbe0cf445488a30a66212a072c0830b3a03ac0728d8c81d7020c2ce8e2281cb13740028199073a) (q (ReplayFast.packedGroup 6 0x1c42039c1b501a101c60bc8ede80df077c25583ce80c7186c02ac31d0632018c6fd401d84260ffc02a801d014d018e182806280db09242cb8ecc80c70c6418d8df880c308ec20940298dc600a202fc31901ba0c8202dc5a500b613c202cc00100b1011e0238b9080b7000438e80598d9a180a023c0471725009618e8024808f011c4a18b9a80af00e41d28012808f2de45cc822d008e3c34350805909fd011e0238b9916f2015c0cc8195047e06440228b8880af015c20a8b9916f2016c1a2822d02fe19f474a86010e3219fc3668319064a15cc2ba82a30cf211dc2ea87650dce0e141b1831280b708b402c8ee0808f2e6419e80470646016620a80578002103a023cb79045a2e6436786cd0d021aa40bf8181033e1804786819903420a7c16381bf0e0e12f45188a2f0d71011600085d6808302b47fe403f800a137a015c00111e6263436f80298d9e245a013c1a9031d00560c98721036e0c0c1304003863a00e4477400180020c740014001807e011c0008029002a25540228026802b0004020805b008e00fc6dd80370029000e01580030002017c25f8e008093066402b4045929235fa00ac8ef1afd000e02380270002010402d8045000600fc03680ab0056264400a8cf519ce075402c40158002010402d8045000600fc0368015006e00ac4c8852d027224fc31c40158056000c4c880450082016c0008923002a012401340038082016c0018037005302b40314015800202b44b24003807e009c015804102be08ac001851b0e5600a400a81d1031e01840c94029808a01ba00ac52d09f2153408e83a10662157c43688550e52162c11a4003804e00ac296804100b60004189867f079200540ca8191031e0b8c0e881eb0622082400180ad01561bfc19a802907422bec3088aea809303240568d3a808b057c0568027008e011402480010daa36ea022c03f008e08cc2b480490002350411c804100b602f401b8139008a18241898e9b065901163f8804502aa0ba40c9406f8002243202bc057079101b639a861f126607540cc8941030d01060af8041008d01a6803891100c308fc0ca851c808301a40308001008200fc1158df91b763c8428d864f1c0101a6023803f004e057c000894912a901964d783c880c700046a0406180563e4402fc0011bf5016e0008c1680af0f5c33f404b8076120a024c00112a9011e0008de8808b08e43f882e502a900fe0008c9a805f091c0cc86f11e1900b618e84f50e2d00ae00080411bf1009e0008dfc804b00e41894023845a0052010c0051dbd006e1a1819b0e16073a00cc2e50199005e2ab8524802b068c0bf401386360c52008c31d0d75003e00b8a8a8013002452f400786360ea2002c0051eae003c0b9802102d6004c00c8007081e1eac07484471fd6008c06983e90106040c06d4005801e05cc010816b086a004c00c8007000a02f400d858d1ffa104c20787ab01d2107c22390290472167436183d10b82005400888cb10de0b8406a80271c81004611c817300222334434888f1faa0a8c2b6874d0ebe17442e984f908ee0e54457401184f208e4012802b10be004429780e30e7210c2015c56d114e230419480d5004f1b746c8402585f21d2c3a686f50ebe10c4217852f0966126c15485d31181005611c87b70f7a1e9c3d687bf0f6615b419480d51c81004600680150022204c3c282131d81006e00380230f56034a002c0071ffa00b400c8f5707d200840ac82e50b42260417482ff0b8a003c0b9816b086a004c003800507a2103c074841f088e08dc2f081310106009c03b801b0a32145c034802b005e00946ce8e5b1c9a2eac71c80b9196900960128170805f21ec4238537111100960bc81a7023e0092015c17919be3574147802a805b0084007817302d6001c12b402b910a21ec44487cf106221e42fe84a107be11ba012cb75048a2eaa011c17912b900862d8801880273d5c00983090602003c00c81731ebe01240b580e702b1004e02d8f5700320c0400383091ebe0124364827d004600140178333002609ec0108173026200ac012802d0f42204c40c87c701aa02bc1a1869908ad00b60bc84e3005a1eb442f80af0fa900b60bc80150c8e1d043d3402b86e221bc40980a510bd00960bc890b07362062011c00f0225008626e85d90b0d004e009830902e63d5c098401386120c440e4805b001e00640b9800509ba004c012827b008a12b40b58021004617842c48445005e017c48d8061007e09441cf804b0c5d0086022802504f6004c188800f00320084015853b1e5500ae0b984ad02d600ac22283090bc210d418881c900b6099c016882f10de1f34409887110ce21ac15584e7008d00b602d830902e6178418881c904ce00140bc833b1f6e00b4271800d005201fc28880a3203a02f401e80f100ae037c32c8ead02521f8c3f087e50ada262202bc7bb0f46141c3df402b861205cc2f084ad02d610d40028311039200bc48d805700be00ac128837080bf01fc522405780b6099c41388130f8e20a41ce8fb707590086007817300320114256816b004a09ec00983090622072402d8301000a13742c3858900ea11140ad802f00fe246c030802100962e6c55882510186206a022c005004a09ec00983090622072402d82670602003c00c817309ba0cd47ab8f5f008a15a42c38589009205ac0ac815b088a) (ReplayFast.packedGroup 6 0x5e00d80f9003e306c01d80d9002e00a408f8c3a80532f14613810d1879005e01d801f0036028c36780d90046005c7ee841501ae0c8c19e8c50802f006c00f803b0046027433f80d900ce005c2cc875900c22f2a011c029189e008c0cc804280c300ec04e873f0cfe00a4627801718a6106c05c8233130e1d3c2ba8b5b06f203dc3aa401789c2103c2ec8415083e04fc0308379002d019e62f8bcf021a30c200fc01b01f2019c00f4081984e14e461b4067832e0034078806700e600ec04e867f0d1601ec1e48197016e18ac5ed8c2d020a309a03dcbb9178614e45e5407397922f8462489491855019e33b8459081e01cc0338a63060211c2021c09d0cfe00a41e48c2e80472f140148bcc803f006c0118ac515722b045638949003e2aea016c69518a5008e00d80891831006e00d802d006e060c05180b7013a1b6473f867f0086008c1d28113131602bc27b840f082a01ec2718107031205fc1a1823f12763ac456e4023806e027433f80b71cfe02040cb80b3004614e4024806309ea02ec03f8c71004231ba05dccbd004232ea059c09d0cfe00fc1e4817f045a32dc01488fc810300dc05b8e7f165a14e40248ad7003e2b2a021c0f9023600dc05b8e7f0036010c0cb808101663cdc11f8deb1d6201fc01b80b71cfe065c6fb8f5d19f902ce04e867f19623e4c01f8327005238ca040c03701be37ca021c02d1649006e016803701f202cc00d80b70102033c021819701fd006e07c802d016600dc05b808116763914065801b1c9902ce01b8ded016e027473f867f0086065c1e48cb9197e007c29c8c6c80872d340248ad8805b044408c8037016e39fc01683a5015e13dc27a840f082a044c08e80fb00f6048c021853918d101ee01b809d0cfe02dc31a80b31d2a192c11583c90176034411080f5030a01ea091ccc501ae331a08ec037023900b601b80b71cfe031401680fb0246049404481270a7201246354127806e02cc74a8d231cca1a542f6803f11f6399a092c0c50dc63cd43624123806e02dc73f81230a72012463941238bae39a2016c0b71cfe091c7b0802d01a2066411586990042331207dc0370166192c0788113023a3f7408f8413082a03ec22c822b09fa01ca08ece23009232a2089c037016e39fc1238f6101a2066447f4111823203e401b80b70222385c089811c823f00fc7ee813b1fd5047601b80cf993e043470d404383320e9419e8043019e262a08dc0371bda0e946f789ab1bd1046607c8ded006e326404e867f1bde06647c98df500420462044c4130696022420741199bd200a46f8411789ea013a07fc0ed1cda012466140cb9c8a03fc7244081806e02dc31a83ab03aa05d4065808100f6045c6924113822603b208bc23f060d044e0cc8e128223032c70940139f8e004a086c22b0213091c06841078306138c66580ed198d040e0d58ffc8203117c7e483791eb204fa07fc19901d903f6019803716ad03ee6508ca5178200dc0654081806e0202063c41b018d037e0cb80df1f1903e601f80011ff903ce01181a30686185a074c0dd06ce0d8c7bc40d989ee039a03bc0d900ed0186055806081cf0e8c05740dd81461b6405a8e91067a252c03140bf845a02fc25e4083872623a4488402f810600bc6a040af9e6a249a04bc33d131e004c1ae838e805f35140178d2901e602bc04b80e7014e350c2fa899501d102be69480f91f32000401080af01ae0372057c0a7015e0cf402c40f99a8603ce2eb80ef80023e62074c92f1acd039e6b28d6b01d2355c47a808d84560232041cd4f010635146948d41012e351c05386cd01de13147a580e681df26540e640839a8200840178d45008a03bc06e8d291a8e350c6a68d3f067a08b402b80830ea22fba077c02101de34a2057c0b10d0202bc74a8d6f0a02355a077c0b10d0202bc74a8d4d0a0234fa017c02f1a6d03b673f8189047e3ac2075c6810c9d03a600880e681533a4405440e78132039a014c0a30051039e57c807d16ed03960cc833d07463c5402180ce81c7000401f40df813a1a2a06ec4f71a95015602a84268093015402440db80aa08f2002c0050269035e002817681ab00141da40d180aa264a066c0550461032e02a838a819301544c240c780aa1aca062c0550839030e02a8fe48183001476b40bf80aa0f5a05bc0550c1902d602a86088167015430a40b180aa1c5a057c0550e2502a602a870c814f015426d40a580aa1c3a051c0551319028602a822281370cf479f8f790d8e0e843858f51121d00be0178d40812b00140008176805f35140178d29008a00fc04a809b0bda025c6a3819901420df46a187031ef21a0c1d085c6814301546b3833d00b2136a04ac005007e00040bb80211a8a350c6a584f70129026e6a4837d1a8e350c6a583a31ef10116022803e812b00140008d4d1a7e08b404c809501362dda015c0550055025619f80951349027e19e81e3128d013e1be804e80230cfc008409d80aa0c4a04dc73115f102661bf83c51ece246204bc4f51a91025602c867e805f353c0178d291a6e351469f8d491a8e091c27a8199012100be69b80211a52353469f802f1a8d024e8138f5481230154342408f800a045c26f408d80aa0ae2032c055032e0192042c0550975020e7aa896902fd020602a899f031501fe055813d0ced01f6002873080ef08ac2a940758746))) (q (q (ReplayFast.packedGroup 6 0x8ac64d4027808e37ea011c023125601cc4978048804700bc3ef8048803f03f403b401b874a037a009cf57002634fc0098c150006004c5928de9006e006a009c0130006007c60d8abf0dd202d474880bf1846305c19f875b00e2307a00fc0130006007660e850d182d004e0018013005e00740628037003e008c1d2802701c6036a013c071007e00ac597402380362caa00fc0371bf60e9459381c11bf900760018013003a00ba009c0130006350457c833f007e016433f80868027000c00f80130045006e0d5801a8027007c01b80128047000c3ef867f1bfa1d2464d401f964e031447b8b2c803b1f7c353867f11f2099200cc35d04b1005e14a80268007000c0228dea800703bc0728ffd008a306464e80031c0d00560718017002203e46f680151be60e8c069808f19fa00645c8807d164a32644488dee803337cc6f684f7006a039c6f9401781c6004400a80d301f23d5c017801700760054497867f0d4e03643478ca4802f004407c801501a63d5c0178017193e08ac6fd801900fa2cac4028e12803315c45cb80c9018e06ec0678e18802f023c00a80f91a120384681401583c217b40d580d71d3900460718045002a37ac00a8019002201f46be8df71722008c488803f032a37a46f7833d019a016c1e14011802a00646fb8b25003e244401f81951bd20cfc00883c300b637ba00ac01712220654803823f002a011407f4017802a006402280171c1a13dc6fc8099172a00747044017808a03b200ac0190046401c488823f032a010c03e8015002e01b402984f50a7e08b401480dd017901b601f805309ea36346c28b7912b235fc19e80932021014e0538017125d010e0118911032a401c11f81e100320d6400a802f0076010c29f822d036e08542a383a1009600a40e086d700e22cca021c03b1b0a03746bf40238032007c03e8f57002e008c0218e1f01ba02ea021c35900f5008e7ab807d002e036200fc01906b23d5c017803b003e008c598801b0175008e1ac8f5700f5007e00c83591eae0384017401d808a01f464e80b71651005648881e10182005407a8f188033007400c8ded003a006400f80ab008a381c70d8e130042386464f8d03085601b200fc01d0032007c7ab802f008a386c7038e130042386411685a501e62cac03e8b971bf6327c1a790190ca1007e00e8d8300330064011845f00823ff40ec837700de007c0218de91a7e32640638b90803f117c1bb83a11f920de40558041008a010c0298e111a0237e47048c9d1e4e007c350405380a603ac6548d4f018e2e82075c22d063e25ac205841b0135014e67f8e050cbe37f2021c0451c1e380c2868e2080470064075401d81c6007401180f91bf604148038911047e065428e80530085041607c804d01f237ec021c0451c0e010c05386cd1c2a2cac03e8b971202384a00ec0f91b05006600c801c81ff24246c040fb852a06f4129864081eb078407a4013867e004c29040f5829a0542076c0ed1b4d03c620a84c2811724246f5401983c2401c1d783cb0116043c7fa8018803b00743fb4015922207840db801504263b3a043cd471a7e31d43a48af8803b0f2c0f09021010e00740c740ed8a5a03ae06980e5808a3602070c03b01b1037e01c80ae81a706ac0698d8881b71b6437186cf06dd034e7fe8d8309ee0e8c0698d7e81ab2bfc021c33f1eb6010a069c0551b09030e19f80c2819700d45bc40c38bd6029a05ece03004237fa05cc035131d02de0758748815313d46e1409b92fa0c9204ac035170901fe01a8b9280f7012c017407780622dda030c0311709014e4b88cc08093247c70c404789ea37fa021c0a9064500b60f982c9053a09bc065402989ea0c9c01f402782d2076c013401f8466014a00bc03b0d3d002627c8046800b03e40048e131eae005c004800501f200bc01d809d016e19fc07180d911fe04247118e1f01da060408f802c802f3d5c004800501f200bc01d8ca1045600a405585d71c110026004804900850026030807f000a005c03580f9001219dc231801f005d0186024807f18c9007e01d801e80930254002804900c20664287823f081e034c20a807680c3001407c807a8093001407c80610091025603f896b000a03e404a80ab00f5025607c80b9000a00ec024407f800a03e405e807b000a066406180f900c300ec030400581c637a403f800501f237b46f78199067a03943468df31bee026c01f837d012a37c203fc5d71bd500164bc8cfd00fe37bc07c8061000a37a407c8ded00762e4403e801b1649001600b80f9007a00146f48033004603461bf805c800b00bc23180051edd01fe6f5807f19f9007e0cc80db013a089c114867f0d161c74277817d030e06240f8824103ae1a6c00f40cf80423852066c4f50215032e34e81d6817713dc70040b9815a00ba044c0350111001606a8489000902ce1b383631e5d022605186e306fe0db47b3813e81032b9c03e8b7080f7384c64f89491a0501ce0188b9680cf00e40188bac802f03e400b80619eae00ba021c0f9193d00b60cc817b00530334682402381f237b200bc0e3002d007e27686b68037028c3678f5b0985005e00d8017003e03e4039803b013a1a2c011808117b9008e04e868b00f61a9c33f8023005216643ac8be3005a30b2014c0a30d9e027433f80e1082a0c8c09f833d06f230b43bb822b12b5) (ReplayFast.packedGroup 5 0xa6035800080330cfc00c852080130014004400b8016009e00280f9004e360a005c0f9001600a402284f7000200446c08e0d1bd601a464e401f8022007a014c00b003b01140088e06801700a4588800b01c612fc6de8907180e36ec01683791f3a34dc38a801d1b8100b603e84bf1b7a241c6038dbb00c201746e0400b9b7e37040228dbd162236ec00a800b018234dc01d80971ae100566df8015008a36f46dd8dc101a22e12014cdbb1b8a13cc6e184f71b7e010422f8d3703b22e140198100804700a4016806306b200ec0658023005d00b66bf8aff067e078c02f402b814a39fc0508085005a39f2013c029004e00140d58d7f01122de403e80d4805300a4013c045004d00a60028d8501d235fa013c0051b01009602a835f128d008e056807c804301fc6fd401f9c1613d470340178076360a00ac0951b7d004e07c802e8023005400040038022000600180011af9000e0008bf71eae000c0008017002606ac01780c51b0a00763678078802f040c0014013800235fa004cd8309ea361a000c01f182a004c00e80090002118c49e80fb0622005a000c01d001203e401f80230002007c06b8c1b0dd200ac60f4009804600fc00f80f9004a008407b8009004e3dbc20a8c1b184a3074611837f045a026a013c01f005e16645e084bd0c9a19446114025803e000c01180f91836307c2fa8c1c803b000c009801f003a009c7b7841500820484495821f0049009e0208121125602b461d8b59186a0e8c01a80ae803b007c00e802f0242012c60d402598a2312403a8b5a803b000c00f801c802f0a5c00b4023982e007e7ab8023003e13e40098003004a00a4021803f004e37bc05186cf067a0d3c02b8cae805300940118003006e028c47b8dee804b37a4011c01f000601c401180250d4e19fc01c85011c06025c7104023803e01c400980290046000a014c0290026007c001807111f2146c25e892f0fbe00c447b8b991256351a014c01f000600a401884c11725007e00f80030026011c0218df101461b8c6f481171bd9011e6f88de9008e06ac208841512ea2e4201bc0371a7d010e01b80430d45009e05186cf000201e4193401f8006004c00f80270092013c497867f0d4e1404132822b007e0c9c04b8cc0809f009c024892f014619fc35386e304ca08ac4b8804f193d012601b8039006200bc4958b96804f01240138062809300dc0338043925600ba00fc0130006010c00f8047835601f200fc041003d010e0018043125e1a9c33f868f1945010e0018013008624bc051867f0d4e1b3c132822b0356328403e890116cd010e0148037006235044958b92805324bc33f86a704ca)) (q (ReplayFast.packedGroup 4 0xfc0038045004200246de8d01193a08ac48a804316510026010852d001200346e04009807a0024122800f98ca00b40234009801e009c52b801d00360022010c0451bd636e401b8dee800f001c01080351721008601080351709008601a8b6700762dc2003c0451b7637e401080068003011400090071222004411f819501163602025cded0093360c68180451c0e00446df8245004e327a01fc045007e35c2014cf9d08c20de47ac8028803f038c00f401b81c6006a023c0e30101010e071807c8083038c207403581c600d2007c045001d00fe0128d80806301140188c9c8077091401340258046360a006c00d004a0272013c22b004d00ae0228d00803f007c19c8ffd1b7d0026004802a804b00240124039801202e201bc009013d00d6004808880670024061401b8012006a018c009011900b600480648053002408a40278012021200fc0090161001e0048006803b002404840198012263a006c009014d002e03180098032007427b80090016003400f80451c1a01c401f8e091c1e37e40008d81068e07840d181b700b615642d78e10803f006401380451b79006600e8019002200a200ec0f9003a007a014c0271b75007e01380f91b7d006600c80b30015006600c800a801303e40268009005218b4041801e8013002405480091b7d) (ReplayFast.packedGroup 3 0x11eae03e4003802e800300040028f57003e004a000c0450006023c00880011bd5001e00b800a8003039401880f9000201146de80451b0201440044001800e003400080431621003600a8007800200240038025048a009c0218ad2800f01240038024800300240258001001a091401181970a1e062434586cd008203c464d400d9b8a0e8c64980d311223702004c0091a0600ac0068ae7006633fa006c0091a06338c67f80190052334c0218442801333fc015801119e20d6401f8039001d0006000803f001236ec6f48cff0076326a004c04b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26376 : (runProg 6 (evenMask 217) (s26376,get4 s26376 0) p26376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h105 h107 h115 h116 h117 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u125 (R u113 (R u105 Z2936 105) 113) 125)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s26376 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R Z4230 u107 107),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1219 32),(R Z5638 u107 107),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),(R Z7091 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7648 u21 21) u85 85) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z346,Z4494,Z346,Z346⟩,⟨(R u96 Z1446 96),(R Z6410 u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2377 112),(R Z7198 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3496⟩,⟨⟨Z634,Z4910,Z634,Z634⟩,⟨(R u96 Z1644 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2743,(R (R Z7334 u21 21) u85 85),Z2743,Z2743⟩,Z3759⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5152,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1934,(R Z6956 u82 82),Z1934,Z1934⟩,⟨Z2990,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2990,Z2990⟩,Z3990⟩⟩,⟨⟨⟨Z184,(R Z4290 u107 107),Z184,Z184⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z5907 u21 21) u85 85),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u105 Z2168 105),(R (R Z7114 u21 21) u85 85),(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3333,(R (R (R Z7675 u21 21) u85 85) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z398,Z4570,Z398,Z398⟩,⟨(R u32 Z1522 32),(R (R Z6494 u89 89) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3553⟩,⟨⟨Z677,Z4981,Z677,Z677⟩,⟨(R (R Z1735 u2 2) u50 50),Z6815,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2779,(R (R Z7356 u98 98) u116 116),Z2779,Z2779⟩,Z3810⟩,⟨⟨Z1004,Z5235,Z1004,Z1004⟩,⟨Z1977,(R (R Z6980 u21 21) u85 85),Z1977,Z1977⟩,⟨(R (R (R Z3051 u107 107) u115 115) u121 121),(R (R Z7526 u82 82) u98 98),(R (R (R Z3051 u107 107) u115 115) u121 121),(R (R (R Z3051 u107 107) u115 115) u121 121)⟩,Z4058⟩⟩,⟨⟨⟨Z256,Z4362,Z256,Z256⟩,⟨Z1371,(R (R Z6122 u21 21) u85 85),Z1371,Z1371⟩,⟨(R u48 Z2260 48),(R Z7139 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R Z7702 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z519,Z4642,Z519,Z519⟩,⟨(R u96 Z1560 96),(R Z6737 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2468 48),(R Z7267 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3619⟩,⟨⟨Z739,Z5069,Z739,Z739⟩,⟨Z1826,(R Z6835 u89 89),Z1826,Z1826⟩,⟨Z2833,(R (R (R Z7424 u21 21) u85 85) u98 98),Z2833,Z2833⟩,Z3849⟩,⟨⟨Z1121,Z5264,Z1121,Z1121⟩,⟨Z2014,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2014,Z2014⟩,⟨(R u125 Z3147 125),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u125 Z3147 125),(R u125 Z3147 125)⟩,Z4118⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4431,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1409 u89 89),(R (R Z6246 u21 21) u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u105 Z2339 105),Z7170,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3439,(R (R Z7754 u98 98) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z588,Z4737,Z588,Z588⟩,⟨(R u96 Z1602 96),(R Z6762 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2553 113),(R Z7307 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3668⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5117,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1880,Z6899,Z1880,Z1880⟩,⟨(R Z2888 u116 116),(R Z7448 u98 98),(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z3875⟩,⟨⟨Z1193,Z5432,Z1193,Z1193⟩,⟨(R u48 Z2035 48),Z7060,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3210,(R Z7619 u116 116),Z3210,Z3210⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4242,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u96 Z1235 96),Z5720,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u105 Z2116 105),Z7098,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3317,(R (R (R Z7654 u21 21) u85 85) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z351 u67 67),Z4510,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3503⟩,⟨⟨Z648,Z4923,Z648,Z648⟩,⟨(R u96 Z1648 96),(R (R Z6800 u82 82) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2750,(R (R Z7339 u21 21) u85 85),Z2750,Z2750⟩,Z3763⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z5178 u107 107),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1953,Z6962,Z1953,Z1953⟩,⟨(R Z2996 u121 121),(R (R (R Z7508 u21 21) u82 82) u85 85),(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z4006⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4306,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1312,(R (R Z5982 u21 21) u85 85),Z1312,Z1312⟩,⟨Z2207,(R Z7119 u89 89),Z2207,Z2207⟩,⟨Z3351,(R (R Z7682 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z443 65),Z4586,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1532 32),Z6618,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3561⟩,⟨⟨Z692,Z4988,Z692,Z692⟩,⟨Z1770,(R (R Z6820 u21 21) u85 85),Z1770,Z1770⟩,⟨(R Z2783 u117 117),(R (R (R Z7399 u21 21) u82 82) u85 85),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3824⟩,⟨⟨Z1021,Z5240,Z1021,Z1021⟩,⟨Z1993,(R Z6989 u89 89),Z1993,Z1993⟩,⟨Z3077,(R Z7536 u82 82),Z3077,Z3077⟩,Z4074⟩⟩,⟨⟨⟨Z263,Z4378,Z263,Z263⟩,⟨Z1376,(R Z6132 u98 98),Z1376,Z1376⟩,⟨(R u112 Z2281 112),(R Z7146 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3413,(R Z7708 u89 89),Z3413,Z3413⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4678 u107 107),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z6743,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2474 112),(R (R Z7280 u74 74) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3635⟩,⟨⟨Z748,Z5077,Z748,Z748⟩,⟨Z1843,Z6851,Z1843,Z1843⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7429 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3856⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5272,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2018,(R Z7045 u74 74),Z2018,Z2018⟩,⟨(R u125 (R (R Z3156 u117 117) u121 121) 125),(R (R Z7576 u21 21) u85 85),(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩,Z4130⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4446 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1418 32),Z6274,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2349 48),(R (R Z7178 u74 74) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,(R Z7785 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R Z612 u74 74),Z4757,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1606 96),(R Z6768 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2647,(R (R Z7314 u82 82) u116 116),Z2647,Z2647⟩,Z3677⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5128,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1892,(R (R Z6906 u74 74) u89 89),Z1892,Z1892⟩,⟨Z2946,(R Z7462 u116 116),Z2946,Z2946⟩,Z3879⟩,⟨⟨(R Z1197 u85 85),Z5537,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2044 48),Z7065,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3235 u61 61),(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),(R Z3235 u61 61),(R Z3235 u61 61)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨Z159,Z4258,Z159,Z159⟩,⟨(R u96 Z1242 96),Z5744,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z7104,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3321,(R (R Z7658 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z377,Z4534,Z377,Z377⟩,⟨(R Z1489 u61 61),(R (R Z6462 u21 21) u85 85),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2399,(R (R Z7210 u74 74) u82 82),Z2399,Z2399⟩,Z3527⟩,⟨⟨Z660,Z4929,Z660,Z660⟩,⟨(R u96 Z1652 96),(R (R Z6806 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2771,(R Z7344 u89 89),Z2771,Z2771⟩,Z3769⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5186,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1966,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1966,Z1966⟩,⟨Z3006,(R (R Z7513 u82 82) u89 89),Z3006,Z3006⟩,(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4322,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1325,Z6051,Z1325,Z1325⟩,⟨(R Z2213 u41 41),(R Z7124 u89 89),(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨Z3375,(R (R Z7689 u89 89) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z472,Z4602,Z472,Z472⟩,⟨(R u96 Z1546 96),(R (R Z6719 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2453 u107 107),(R (R (R Z7242 u74 74) u89 89) u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3595⟩,⟨⟨(R Z720 u74 74),Z5058,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6825 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2795,(R Z7406 u82 82),Z2795,Z2795⟩,Z3828⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5247,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1999,(R Z7022 u116 116),Z1999,Z1999⟩,⟨Z3094,(R (R Z7554 u82 82) u116 116),Z3094,Z3094⟩,Z4086⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4398 u107 107),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1383,Z6155,Z1383,Z1383⟩,⟨Z2295,(R Z7159 u116 116),Z2295,Z2295⟩,⟨Z3424,(R (R Z7719 u89 89) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4694,(R (R Z560 u67 67) u107 107),(R (R Z560 u67 67) u107 107)⟩,⟨(R u32 Z1578 32),(R Z6751 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2480 112),Z7294,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3642⟩,⟨⟨Z764,Z5093,Z764,Z764⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6870 u116 116),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2864,(R (R Z7434 u89 89) u98 98),Z2864,Z2864⟩,Z3861⟩,⟨⟨Z1148,(R Z5298 u107 107),Z1148,Z1148⟩,⟨Z2024,(R Z7050 u74 74),Z2024,Z2024⟩,⟨(R Z3180 u61 61),(R Z7585 u89 89),(R Z3180 u61 61),(R Z3180 u61 61)⟩,Z4146⟩⟩,⟨⟨⟨Z309,Z4462,Z309,Z309⟩,⟨(R u32 Z1425 32),(R Z6310 u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2359 48),(R Z7185 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3463,Z7813,Z3463,Z3463⟩⟩,⟨⟨Z618,Z4773,Z618,Z618⟩,⟨(R u32 Z1629 32),(R Z6773 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7320 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3708⟩,⟨⟨Z830,Z5140,Z830,Z830⟩,⟨Z1899,(R (R Z6920 u21 21) u85 85),Z1899,Z1899⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7489 u21 21) u82 82) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3883⟩,⟨⟨(R u32 Z1203 32),Z5600,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z7074,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u125 Z3250 125),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u125 Z3250 125),(R u125 Z3250 125)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4274,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1250,Z5759,Z1250,Z1250⟩,⟨Z2154,(R (R Z7109 u21 21) u85 85),Z2154,Z2154⟩,⟨Z3325,(R (R Z7664 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z382,Z4554,Z382,Z382⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6477 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2405 48),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3534⟩,⟨⟨(R Z669 u69 69),Z4956,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6810,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2775,(R Z7349 u89 89),Z2775,Z2775⟩,Z3793⟩,⟨⟨Z993,Z5211,Z993,Z993⟩,⟨(R Z1973 u98 98),(R (R (R Z6976 u21 21) u85 85) u116 116),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7518 u82 82) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4338,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z6106,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2248 48),(R Z7132 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3388,(R (R Z7695 u89 89) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4618,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),(R Z6731 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2460 48),(R Z7257 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3615⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨Z1819,(R Z6830 u89 89),Z1819,Z1819⟩,⟨(R Z2810 u51 51),(R Z7412 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3832⟩,⟨⟨Z1095,Z5260,Z1095,Z1095⟩,⟨Z2006,(R Z7037 u74 74),Z2006,Z2006⟩,⟨(R Z3104 u116 116),(R (R (R Z7567 u21 21) u85 85) u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4102⟩⟩,⟨⟨⟨Z288,Z4418,Z288,Z288⟩,⟨Z1404,(R (R Z6194 u74 74) u98 98),Z1404,Z1404⟩,⟨(R u125 (R u105 Z2333 105) 125),Z7164,(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3433,(R Z7728 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z565,Z4722,Z565,Z565⟩,⟨(R u32 Z1582 32),(R Z6756 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2487 112),(R Z7301 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651⟩,⟨⟨Z773,Z5104,Z773,Z773⟩,⟨Z1871,(R Z6891 u98 98),Z1871,Z1871⟩,⟨Z2870,(R Z7439 u89 89),Z2870,Z2870⟩,Z3866⟩,⟨⟨Z1173,Z5306,Z1173,Z1173⟩,⟨Z2028,(R (R Z7056 u21 21) u85 85),Z2028,Z2028⟩,⟨(R u125 Z3189 125),(R Z7595 u98 98),(R u125 Z3189 125),(R u125 Z3189 125)⟩,Z4158⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4478,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1432 32),(R (R Z6362 u82 82) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2363 48),(R Z7193 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3488⟩,⟨⟨Z626,Z4854,Z626,Z626⟩,⟨(R u32 Z1638 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2734,Z7328,Z2734,Z2734⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5144,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,(R (R (R Z6947 u21 21) u82 82) u85 85),Z1924,Z1924⟩,⟨Z2985,(R Z7497 u82 82),Z2985,Z2985⟩,Z3974⟩,⟨⟨(R u32 Z1212 32),Z5625,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),(R (R Z7085 u82 82) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7643 u21 21) u85 85) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1221 32),(R Z5640 u107 107),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),(R Z7092 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7649 u21 21) u85 85) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4498,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2378 112),(R Z7199 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3498⟩,⟨⟨Z638,Z4911,Z638,Z638⟩,⟨(R u96 Z1645 96),(R (R Z6796 u82 82) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2744,(R (R Z7335 u21 21) u85 85),Z2744,Z2744⟩,Z3760⟩,⟨⟨Z936,Z5160,Z936,Z936⟩,⟨Z1943,(R Z6957 u82 82),Z1943,Z1943⟩,⟨Z2991,(R (R (R Z7504 u21 21) u82 82) u85 85),Z2991,Z2991⟩,Z3994⟩⟩,⟨⟨⟨Z185,Z4294,Z185,Z185⟩,⟨(R (R Z1280 u9 9) u57 57),Z5966,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7115 u21 21) u85 85),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3335,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z403,Z4574,Z403,Z403⟩,⟨(R u32 Z1523 32),(R Z6538 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3555⟩,⟨⟨Z678,Z4983,Z678,Z678⟩,⟨(R (R Z1736 u2 2) u50 50),Z6816,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2780,(R Z7364 u116 116),Z2780,Z2780⟩,Z3813⟩,⟨⟨Z1005,Z5236,Z1005,Z1005⟩,⟨Z1989,(R Z6984 u89 89),Z1989,Z1989⟩,⟨Z3052,(R (R Z7528 u82 82) u98 98),Z3052,Z3052⟩,Z4062⟩⟩,⟨⟨⟨Z257,Z4366,Z257,Z257⟩,⟨Z1373,(R (R Z6123 u21 21) u85 85),Z1373,Z1373⟩,⟨(R u48 Z2261 48),Z7141,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,(R Z7703 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z522,Z4646,Z522,Z522⟩,⟨(R u96 Z1561 96),(R Z6738 u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),(R Z7268 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩,⟨⟨Z740,Z5070,Z740,Z740⟩,⟨Z1828,(R Z6836 u89 89),Z1828,Z1828⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7425 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3852⟩,⟨⟨Z1137,Z5265,Z1137,Z1137⟩,⟨Z2015,(R (R Z7042 u74 74) u89 89),Z2015,Z2015⟩,⟨(R u125 (R (R Z3152 u117 117) u121 121) 125),(R (R Z7573 u21 21) u85 85),(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩,Z4122⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4434,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1410 u89 89),(R Z6254 u98 98),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u125 (R u105 Z2340 105) 125),(R Z7175 u74 74),(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,⟨Z3445,(R (R Z7756 u98 98) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z590,Z4741,Z590,Z590⟩,⟨(R u96 Z1603 96),(R Z6765 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z7308 u21 21) u82 82) u85 85),(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z2574 u82 82) u98 98) u116 116)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5121 u107 107),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1881,(R Z6902 u74 74),Z1881,Z1881⟩,⟨Z2890,(R Z7450 u98 98),Z2890,Z2890⟩,Z3876⟩,⟨⟨Z1194,Z5459,Z1194,Z1194⟩,⟨(R u48 Z2038 48),(R Z7062 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3211,(R Z7621 u116 116),Z3211,Z3211⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1236 96),Z5727,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R u105 (R Z2130 u97 97) 105) u107 107) u121 121),Z7099,(R (R (R u105 (R Z2130 u97 97) 105) u107 107) u121 121),(R (R (R u105 (R Z2130 u97 97) 105) u107 107) u121 121)⟩,⟨Z3318,(R (R Z7655 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4514,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),(R (R Z6457 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3505⟩,⟨⟨Z651,Z4924,Z651,Z651⟩,⟨(R u96 Z1649 96),(R Z6802 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2754,(R (R Z7340 u21 21) u85 85),Z2754,Z2754⟩,Z3764⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5183,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1954,(R Z6965 u116 116),Z1954,Z1954⟩,⟨(R Z2997 u121 121),(R (R (R Z7509 u21 21) u82 82) u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z4010⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4310,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1315,(R Z5990 u98 98),Z1315,Z1315⟩,⟨Z2209,(R Z7120 u89 89),Z2209,Z2209⟩,⟨Z3352,(R (R Z7683 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4590,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1533 32),(R Z6665 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩,⟨⟨Z695,Z5002,Z695,Z695⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6821 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z2785 u117 117),(R (R Z7400 u82 82) u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3825⟩,⟨⟨Z1023,(R Z5241 u107 107),Z1023,Z1023⟩,⟨Z1996,(R Z6990 u89 89),Z1996,Z1996⟩,⟨Z3078,(R Z7543 u82 82),Z3078,Z3078⟩,Z4078⟩⟩,⟨⟨⟨Z267,Z4382,Z267,Z267⟩,⟨Z1378,Z6149,Z1378,Z1378⟩,⟨(R u112 Z2285 112),Z7149,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,(R Z7709 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z544,(R Z4682 u107 107),Z544,Z544⟩,⟨(R u32 Z1575 32),(R Z6748 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2476 112),(R (R Z7281 u74 74) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3637⟩,⟨⟨Z749,Z5078,Z749,Z749⟩,⟨Z1853,Z6852,Z1853,Z1853⟩,⟨Z2840,(R (R Z7430 u21 21) u85 85),Z2840,Z2840⟩,Z3858⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5280,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2019,(R (R Z7047 u74 74) u116 116),Z2019,Z2019⟩,⟨(R u125 (R (R Z3157 u117 117) u121 121) 125),(R Z7579 u89 89),(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩,Z4134⟩⟩,⟨⟨⟨Z300,Z4454,Z300,Z300⟩,⟨(R u32 Z1419 32),Z6278,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2350 48),(R Z7179 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,Z7792,Z3456,Z3456⟩⟩,⟨⟨(R Z614 u74 74),Z4758,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1607 96),(R Z6769 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2648,(R Z7316 u82 82),Z2648,Z2648⟩,Z3679⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5133,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1894,(R (R Z6911 u74 74) u116 116),Z1894,Z1894⟩,⟨Z2958,(R Z7474 u116 116),Z2958,Z2958⟩,Z3880⟩,⟨⟨(R Z1198 u85 85),Z5591,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2045 48),Z7066,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3236,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3236,Z3236⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨Z160,Z4262,Z160,Z160⟩,⟨(R u96 Z1244 96),Z5745,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R u105 (R Z2135 u97 97) 105) u107 107) u121 121),Z7105,(R (R (R u105 (R Z2135 u97 97) 105) u107 107) u121 121),(R (R (R u105 (R Z2135 u97 97) 105) u107 107) u121 121)⟩,⟨Z3322,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z378,Z4542,Z378,Z378⟩,⟨(R (R Z1490 u21 21) u61 61),(R (R (R Z6469 u21 21) u85 85) u116 116),(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨Z2401,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2401,Z2401⟩,Z3528⟩,⟨⟨(R Z665 u69 69),Z4932,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1653 96),(R Z6807 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2772,(R Z7345 u89 89),Z2772,Z2772⟩,Z3771⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5195,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1970,(R (R (R Z6972 u21 21) u85 85) u98 98),Z1970,Z1970⟩,⟨Z3009,(R (R Z7514 u82 82) u89 89),Z3009,Z3009⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4326,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1327,(R (R Z6053 u21 21) u85 85),Z1327,Z1327⟩,⟨Z2214,(R Z7125 u89 89),Z2214,Z2214⟩,⟨Z3378,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z475,Z4606,Z475,Z475⟩,⟨(R u96 Z1547 96),(R Z6720 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2456 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3596⟩,⟨⟨Z721,Z5060,Z721,Z721⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),(R (R Z6826 u21 21) u85 85),(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115)⟩,⟨Z2796,(R Z7407 u82 82),Z2796,Z2796⟩,Z3829⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5253,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2001,(R Z7025 u116 116),Z2001,Z2001⟩,⟨(R Z3099 u116 116),(R (R Z7555 u82 82) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4090⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4406,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1395,(R (R (R Z6185 u21 21) u74 74) u85 85),Z1395,Z1395⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z7160 u116 116),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3425,(R (R Z7720 u89 89) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4710,(R (R Z562 u67 67) u107 107),(R (R Z562 u67 67) u107 107)⟩,⟨(R u32 Z1579 32),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2481 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3644⟩,⟨⟨Z765,Z5095,Z765,Z765⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6872 u116 116),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2865,(R Z7435 u89 89),Z2865,Z2865⟩,Z3862⟩,⟨⟨Z1154,Z5303,Z1154,Z1154⟩,⟨Z2025,(R Z7051 u74 74),Z2025,Z2025⟩,⟨(R Z3181 u61 61),(R (R Z7591 u98 98) u116 116),(R Z3181 u61 61),(R Z3181 u61 61)⟩,Z4147⟩⟩,⟨⟨⟨Z310,Z4466,Z310,Z310⟩,⟨(R u32 Z1426 32),Z6334,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2360 48),(R Z7186 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3464,(R Z7835 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z620,Z4774,Z620,Z620⟩,⟨(R u32 Z1632 32),Z6775,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u49 Z2682 49),(R Z7321 u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5141,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6921 u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7490 u82 82) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3884⟩,⟨⟨(R u32 Z1206 32),(R Z5602 u107 107),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),(R Z7076 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u125 Z3252 125),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u125 Z3252 125),(R u125 Z3252 125)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4278,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,Z5879,Z1255,Z1255⟩,⟨Z2156,(R (R Z7110 u21 21) u85 85),Z2156,Z2156⟩,⟨Z3326,(R (R Z7665 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z383,Z4558,Z383,Z383⟩,⟨Z1519,(R (R Z6478 u21 21) u85 85),Z1519,Z1519⟩,⟨(R u48 Z2406 48),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3536⟩,⟨⟨(R Z670 u69 69),Z4971,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6812 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2776,(R Z7350 u89 89),Z2776,Z2776⟩,Z3794⟩,⟨⟨Z999,Z5217,Z999,Z999⟩,⟨Z1974,(R (R Z6977 u21 21) u85 85),Z1974,Z1974⟩,⟨Z3032,(R (R Z7519 u82 82) u89 89),Z3032,Z3032⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4346 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6114 u82 82),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2249 48),(R Z7133 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3392,(R Z7697 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z4626 u107 107),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),Z6732,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2461 48),(R Z7260 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3616⟩,⟨⟨Z736,Z5066,Z736,Z736⟩,⟨Z1820,(R Z6831 u89 89),Z1820,Z1820⟩,⟨Z2821,(R Z7413 u98 98),Z2821,Z2821⟩,Z3842⟩,⟨⟨Z1114,Z5261,Z1114,Z1114⟩,⟨Z2007,(R Z7038 u74 74),Z2007,Z2007⟩,⟨(R u125 Z3134 125),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u125 Z3134 125),(R u125 Z3134 125)⟩,Z4106⟩⟩,⟨⟨⟨Z289,Z4422,Z289,Z289⟩,⟨Z1406,(R Z6202 u74 74),Z1406,Z1406⟩,⟨(R u125 Z2335 125),Z7165,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3434,(R Z7730 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z567,Z4726,Z567,Z567⟩,⟨(R u96 Z1599 96),(R (R Z6758 u74 74) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7302,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3654⟩,⟨⟨Z774,Z5105,Z774,Z774⟩,⟨Z1873,(R Z6895 u116 116),Z1873,Z1873⟩,⟨Z2876,(R Z7441 u89 89),Z2876,Z2876⟩,Z3868⟩,⟨⟨Z1181,Z5342,Z1181,Z1181⟩,⟨Z2029,(R Z7057 u89 89),Z2029,Z2029⟩,⟨(R u125 Z3191 125),Z7600,(R u125 Z3191 125),(R u125 Z3191 125)⟩,Z4162⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4482,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1440 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2364 48),(R Z7194 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3489⟩,⟨⟨Z627,(R Z4862 u107 107),Z627,Z627⟩,⟨(R u32 Z1639 32),(R Z6783 u98 98),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2736,Z7330,Z2736,Z2736⟩,Z3735⟩,⟨⟨Z894,Z5145,Z894,Z894⟩,⟨Z1929,(R (R Z6948 u82 82) u89 89),Z1929,Z1929⟩,⟨Z2986,(R Z7499 u82 82),Z2986,Z2986⟩,Z3978⟩,⟨⟨(R u32 Z1215 32),(R Z5626 u107 107),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),(R Z7087 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7644 u21 21) u85 85) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4235,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1229 96),Z5658,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),(R Z7093 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7650 u21 21) u85 85) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4502,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2385 112),(R (R Z7202 u74 74) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3500⟩,⟨⟨(R Z640 u9 9),Z4912,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1646 96),(R Z6797 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2748,(R (R (R Z7337 u21 21) u85 85) u116 116),Z2748,Z2748⟩,Z3761⟩,⟨⟨Z941,Z5167,Z941,Z941⟩,⟨Z1948,(R (R Z6959 u21 21) u85 85),Z1948,Z1948⟩,⟨(R Z2993 u121 121),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z3998⟩⟩,⟨⟨⟨Z186,Z4298,Z186,Z186⟩,⟨Z1307,(R Z5974 u82 82),Z1307,Z1307⟩,⟨Z2197,(R (R Z7116 u21 21) u85 85),Z2197,Z2197⟩,⟨Z3337,(R (R Z7678 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z404,Z4578,Z404,Z404⟩,⟨(R u32 Z1530 32),(R Z6549 u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3559⟩,⟨⟨Z679,Z4984,Z679,Z679⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R Z2781 u117 117),(R Z7371 u116 116),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3821⟩,⟨⟨Z1014,Z5237,Z1014,Z1014⟩,⟨Z1990,(R (R Z6986 u89 89) u116 116),Z1990,Z1990⟩,⟨Z3054,(R (R Z7533 u82 82) u116 116),Z3054,Z3054⟩,Z4066⟩⟩,⟨⟨⟨Z261,Z4370,Z261,Z261⟩,⟨Z1374,(R Z6126 u89 89),Z1374,Z1374⟩,⟨(R u112 Z2279 112),Z7142,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3399,(R (R Z7706 u89 89) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z531,(R Z4650 u107 107),Z531,Z531⟩,⟨Z1572,Z6739,Z1572,Z1572⟩,⟨(R u112 Z2472 112),(R (R Z7278 u74 74) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3632⟩,⟨⟨Z745,Z5071,Z745,Z745⟩,⟨Z1830,(R (R Z6842 u98 98) u116 116),Z1830,Z1830⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7426 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3854⟩,⟨⟨Z1141,Z5266,Z1141,Z1141⟩,⟨Z2016,(R (R Z7043 u74 74) u98 98),Z2016,Z2016⟩,⟨(R u125 (R (R Z3153 u117 117) u121 121) 125),(R (R Z7574 u21 21) u85 85),(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩,Z4123⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4438,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1412 u89 89),(R Z6270 u116 116),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u125 Z2341 125),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3452,(R Z7783 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z591,Z4743,Z591,Z591⟩,⟨(R u96 Z1604 96),Z6766,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2645,(R (R Z7309 u82 82) u89 89),Z2645,Z2645⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5122,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1886,(R (R Z6903 u74 74) u82 82),Z1886,Z1886⟩,⟨(R Z2891 u116 116),(R Z7455 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3877⟩,⟨⟨(R Z1195 u85 85),Z5464,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2039 48),Z7063,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3232 u61 61),Z7627,(R Z3232 u61 61),(R Z3232 u61 61)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨Z141,Z4250,Z141,Z141⟩,⟨(R u96 Z1238 96),Z5733,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R u105 (R Z2131 u97 97) 105) u107 107),(R Z7101 u116 116),(R (R u105 (R Z2131 u97 97) 105) u107 107),(R (R u105 (R Z2131 u97 97) 105) u107 107)⟩,⟨Z3319,(R (R Z7656 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z353,Z4522,Z353,Z353⟩,⟨(R u96 Z1458 96),(R (R Z6458 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2389 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3506⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u96 Z1650 96),(R Z6803 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2755 u50 50),(R (R Z7341 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3765⟩,⟨⟨Z967,Z5184,Z967,Z967⟩,⟨Z1959,Z6966,Z1959,Z1959⟩,⟨Z2999,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2999,Z2999⟩,Z4014⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4314,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1316,(R Z6035 u74 74),Z1316,Z1316⟩,⟨(R Z2211 u41 41),(R (R Z7122 u89 89) u116 116),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3359,(R (R Z7685 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4594,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1534 32),(R Z6717 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2436 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3589⟩,⟨⟨Z697,Z5007,Z697,Z697⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z6823 u21 21) u85 85) u116 116),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2787,(R Z7403 u82 82),Z2787,Z2787⟩,Z3826⟩,⟨⟨(R Z1036 u82 82),Z5242,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1997,(R Z6993 u98 98),Z1997,Z1997⟩,⟨Z3082,(R (R Z7552 u82 82) u116 116),Z3082,Z3082⟩,Z4082⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4386,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1380,Z6150,Z1380,Z1380⟩,⟨(R u112 Z2286 112),Z7150,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3418,(R Z7710 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z550,(R Z4686 u107 107),Z550,Z550⟩,⟨(R u32 Z1576 32),(R Z6749 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2477 112),(R Z7284 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3639⟩,⟨⟨Z761,Z5083,Z761,Z761⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6857 u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2841,(R (R Z7431 u21 21) u85 85),Z2841,Z2841⟩,Z3859⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5287,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2021,(R Z7048 u74 74),Z2021,Z2021⟩,⟨Z3158,(R (R Z7582 u89 89) u116 116),Z3158,Z3158⟩,Z4138⟩⟩,⟨⟨⟨Z302,Z4455,Z302,Z302⟩,⟨(R u32 Z1420 32),(R (R Z6301 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2351 48),(R Z7180 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R Z7804 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z616,Z4761,Z616,Z616⟩,⟨(R u96 Z1608 96),Z6770,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7317 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3680⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5138,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1896,(R Z6914 u74 74),Z1896,Z1896⟩,⟨Z2959,(R Z7475 u116 116),Z2959,Z2959⟩,Z3881⟩,⟨⟨(R Z1200 u85 85),(R Z5592 u107 107),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2047 48),(R Z7068 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u125 Z3248 125),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u125 Z3248 125),(R u125 Z3248 125)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨Z161,Z4266,Z161,Z161⟩,⟨(R u96 Z1245 96),Z5746,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2136,Z2136⟩,⟨Z3323,(R (R Z7662 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z379,Z4546,Z379,Z379⟩,⟨(R u125 Z1502 125),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2402 48),(R (R Z7221 u74 74) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3531⟩,⟨⟨(R Z666 u69 69),Z4939,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1655 96),(R Z6808 u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2773,(R (R Z7347 u89 89) u116 116),Z2773,Z2773⟩,Z3773⟩,⟨⟨Z989,Z5197,Z989,Z989⟩,⟨(R Z1971 u98 98),(R (R Z6973 u21 21) u85 85),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z3018,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3018,Z3018⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4330,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6054 u21 21) u85 85),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2242,(R Z7129 u98 98),Z2242,Z2242⟩,⟨Z3384,(R (R Z7692 u89 89) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z478,Z4610,Z478,Z478⟩,⟨(R u96 Z1548 96),(R Z6725 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2458 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3613⟩,⟨⟨(R Z723 u74 74),Z5062,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R (R Z6827 u21 21) u85 85),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115)⟩,⟨Z2797,(R Z7408 u82 82),Z2797,Z2797⟩,Z3830⟩,⟨⟨(R Z1040 u116 116),Z5258,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2002,Z7027,Z2002,Z2002⟩,⟨Z3101,(R Z7558 u82 82),Z3101,Z3101⟩,Z4094⟩⟩,⟨⟨⟨Z286,Z4407,Z286,Z286⟩,⟨Z1396,(R (R (R Z6186 u21 21) u74 74) u85 85),Z1396,Z1396⟩,⟨(R Z2319 u61 61),(R Z7161 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,(R (R Z7721 u89 89) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4714,(R (R Z563 u67 67) u107 107),(R (R Z563 u67 67) u107 107)⟩,⟨(R u32 Z1580 32),(R (R Z6753 u74 74) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2483 112),(R Z7296 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3647⟩,⟨⟨Z771,Z5097,Z771,Z771⟩,⟨(R Z1869 u116 116),Z6878,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2866,(R Z7436 u89 89),Z2866,Z2866⟩,Z3863⟩,⟨⟨Z1167,Z5304,Z1167,Z1167⟩,⟨Z2026,(R Z7054 u82 82),Z2026,Z2026⟩,⟨(R Z3182 u61 61),(R Z7592 u98 98),(R Z3182 u61 61),(R Z3182 u61 61)⟩,Z4150⟩⟩,⟨⟨⟨Z314,Z4470,Z314,Z314⟩,⟨(R u32 Z1430 32),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R Z7837 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z621,Z4779,Z621,Z621⟩,⟨(R u32 Z1633 32),Z6776,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2687 49),(R Z7322 u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5142 u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6930,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7491 u82 82) u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3885⟩,⟨⟨(R u32 Z1209 32),Z5603,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R Z7082 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3254,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3254,Z3254⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨Z179,Z4282,Z179,Z179⟩,⟨(R Z1275 u9 9),Z5883,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2162,(R (R (R Z7112 u21 21) u85 85) u116 116),Z2162,Z2162⟩,⟨Z3327,(R (R (R Z7673 u21 21) u85 85) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z386,Z4562,Z386,Z386⟩,⟨(R u32 Z1520 32),(R (R Z6482 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3540⟩,⟨⟨Z671,Z4979,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6813,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2777,(R Z7351 u89 89),Z2777,Z2777⟩,Z3799⟩,⟨⟨Z1001,Z5224,Z1001,Z1001⟩,⟨(R Z1975 u98 98),(R (R Z6978 u21 21) u85 85),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R (R Z3046 u107 107) u115 115) u121 121),(R (R Z7520 u82 82) u89 89),(R (R (R Z3046 u107 107) u115 115) u121 121),(R (R (R Z3046 u107 107) u115 115) u121 121)⟩,Z4050⟩⟩,⟨⟨⟨Z247,Z4354,Z247,Z247⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z6115 u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2255 48),(R Z7135 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3393,(R (R Z7699 u89 89) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z512,Z4634,Z512,Z512⟩,⟨(R u96 Z1558 96),(R Z6734 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2462 48),(R Z7262 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3617⟩,⟨⟨Z737,(R Z5067 u107 107),Z737,Z737⟩,⟨Z1821,(R (R Z6833 u89 89) u116 116),Z1821,Z1821⟩,⟨Z2822,Z7421,Z2822,Z2822⟩,Z3847⟩,⟨⟨Z1115,(R Z5262 u107 107),Z1115,Z1115⟩,⟨Z2009,(R (R Z7039 u74 74) u82 82),Z2009,Z2009⟩,⟨(R u125 Z3135 125),(R (R Z7569 u21 21) u85 85),(R u125 Z3135 125),(R u125 Z3135 125)⟩,Z4110⟩⟩,⟨⟨⟨Z292,Z4426,Z292,Z292⟩,⟨(R Z1407 u89 89),(R Z6238 u82 82),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u125 Z2337 125),Z7167,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3436,(R Z7733 u98 98),Z3436,Z3436⟩⟩,⟨⟨Z568,Z4730,Z568,Z568⟩,⟨(R u96 Z1600 96),(R Z6760 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2510 113),Z7304,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3660⟩,⟨⟨Z775,Z5110,Z775,Z775⟩,⟨Z1874,Z6896,Z1874,Z1874⟩,⟨Z2882,(R Z7442 u89 89),Z2882,Z2882⟩,Z3873⟩,⟨⟨Z1184,(R Z5346 u107 107),Z1184,Z1184⟩,⟨Z2030,(R Z7058 u98 98),Z2030,Z2030⟩,⟨(R u125 Z3193 125),Z7602,(R u125 Z3193 125),(R u125 Z3193 125)⟩,(R Z4166 u107 107)⟩⟩,⟨⟨⟨Z334,Z4486,Z334,Z334⟩,⟨(R u96 Z1444 96),(R (R Z6402 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2375 112),(R (R Z7196 u74 74) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3493⟩,⟨⟨Z628,Z4904,Z628,Z628⟩,⟨(R u32 Z1642 32),(R Z6793 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2738,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2738,Z2738⟩,Z3756⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5146,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1930,(R (R Z6953 u82 82) u116 116),Z1930,Z1930⟩,⟨Z2988,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z2988,Z2988⟩,Z3982⟩,⟨⟨(R u32 Z1216 32),(R Z5632 u107 107),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4238,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1232 96),Z5712,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2079,(R (R Z7095 u21 21) u85 85),Z2079,Z2079⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7652 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4506,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2386 112),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3501⟩,⟨⟨Z647,Z4916,Z647,Z647⟩,⟨(R u96 Z1647 96),(R Z6798 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2749,(R (R Z7338 u21 21) u85 85),Z2749,Z2749⟩,Z3762⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5173,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1950,(R Z6961 u98 98),Z1950,Z1950⟩,⟨(R Z2994 u121 121),(R (R (R Z7507 u21 21) u82 82) u85 85),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z4002⟩⟩,⟨⟨⟨Z187,Z4302,Z187,Z187⟩,⟨Z1309,(R (R Z5981 u21 21) u85 85),Z1309,Z1309⟩,⟨Z2206,(R (R Z7118 u89 89) u98 98),Z2206,Z2206⟩,⟨Z3339,(R (R Z7680 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z405,Z4582,Z405,Z405⟩,⟨(R u32 Z1531 32),Z6585,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3560⟩,⟨⟨Z680,(R Z4985 u107 107),Z680,Z680⟩,⟨Z1765,(R (R (R Z6819 u21 21) u85 85) u98 98),Z1765,Z1765⟩,⟨(R Z2782 u117 117),(R Z7386 u116 116),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3823⟩,⟨⟨Z1015,Z5239,Z1015,Z1015⟩,⟨Z1992,(R Z6987 u89 89),Z1992,Z1992⟩,⟨Z3075,(R Z7535 u82 82),Z3075,Z3075⟩,Z4070⟩⟩,⟨⟨⟨Z262,Z4374,Z262,Z262⟩,⟨Z1375,(R Z6130 u98 98),Z1375,Z1375⟩,⟨(R u112 Z2280 112),Z7143,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3412,(R Z7707 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4674 u107 107),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6742 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),(R (R Z7279 u74 74) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3633⟩,⟨⟨Z747,Z5072,Z747,Z747⟩,⟨Z1834,(R Z6850 u116 116),Z1834,Z1834⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7428 u21 21) u85 85) u116 116),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3855⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5267,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2017,(R Z7044 u74 74),Z2017,Z2017⟩,⟨(R u125 (R Z3155 u117 117) 125),(R (R Z7575 u21 21) u85 85),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩,Z4126⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4442,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1413,(R Z6272 u116 116),Z1413,Z1413⟩,⟨Z2348,(R (R Z7177 u74 74) u89 89),Z2348,Z2348⟩,⟨Z3454,(R Z7784 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z601,Z4751,Z601,Z601⟩,⟨(R u96 Z1605 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2646,(R (R Z7310 u82 82) u98 98),Z2646,Z2646⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5127,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1887,(R (R (R Z6905 u21 21) u74 74) u85 85),Z1887,Z1887⟩,⟨(R Z2892 u116 116),Z7456,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3878⟩,⟨⟨(R Z1196 u85 85),Z5511,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2041 48),Z7064,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3234 u61 61),Z7628,(R Z3234 u61 61),(R Z3234 u61 61)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨Z158,Z4254,Z158,Z158⟩,⟨(R u96 Z1241 96),Z5743,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R u105 (R Z2133 u97 97) 105) u107 107) u121 121),Z7103,(R (R (R u105 (R Z2133 u97 97) 105) u107 107) u121 121),(R (R (R u105 (R Z2133 u97 97) 105) u107 107) u121 121)⟩,⟨Z3320,(R (R Z7657 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z374,(R Z4530 u107 107),Z374,Z374⟩,⟨Z1466,(R (R Z6461 u21 21) u85 85),Z1466,Z1466⟩,⟨(R u112 Z2390 112),(R (R (R Z7209 u74 74) u82 82) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3515⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨(R u96 Z1651 96),(R Z6804 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2757 u50 50),(R (R Z7343 u89 89) u98 98),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3767⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5185,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1960,Z6969,Z1960,Z1960⟩,⟨Z3005,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3005,Z3005⟩,Z4018⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4318,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1317,Z6049,Z1317,Z1317⟩,⟨(R Z2212 u41 41),(R Z7123 u89 89),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3372,(R (R Z7688 u89 89) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z471,(R Z4598 u107 107),Z471,Z471⟩,⟨(R u32 Z1535 32),Z6718,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2437 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3591⟩,⟨⟨(R Z719 u74 74),Z5012,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6824 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2791,(R (R Z7405 u82 82) u116 116),Z2791,Z2791⟩,Z3827⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5244,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1998,Z7014,Z1998,Z1998⟩,⟨Z3088,(R (R Z7553 u82 82) u116 116),Z3088,Z3088⟩,Z4083⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4390,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1381,Z6151,Z1381,Z1381⟩,⟨(R u112 Z2287 112),(R Z7158 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3420,(R (R Z7718 u89 89) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R Z559 u67 67),(R Z4690 u107 107),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z6750 u74 74) u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),(R Z7288 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3641⟩,⟨⟨Z762,Z5091,Z762,Z762⟩,⟨(R Z1866 u98 98),(R Z6869 u116 116),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2861,(R (R Z7432 u21 21) u85 85),Z2861,Z2861⟩,Z3860⟩,⟨⟨(R Z1147 u82 82),Z5293,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2022,(R Z7049 u74 74),Z2022,Z2022⟩,⟨(R Z3179 u61 61),(R Z7584 u89 89),(R Z3179 u61 61),(R Z3179 u61 61)⟩,Z4142⟩⟩,⟨⟨⟨Z308,Z4458,Z308,Z308⟩,⟨(R u32 Z1424 32),(R (R Z6302 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2352 48),(R Z7183 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3462,(R Z7806 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R Z617 u74 74),Z4763,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1628 32),Z6771,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7318 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3684⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5139,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1897,(R Z6915 u74 74),Z1897,Z1897⟩,⟨Z2962,(R Z7476 u116 116),Z2962,Z2962⟩,Z3882⟩,⟨⟨Z1201,Z5599,Z1201,Z1201⟩,⟨(R u48 Z2048 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u125 Z3249 125),(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R u125 Z3249 125),(R u125 Z3249 125)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4270,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z5757,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2151,(R (R (R Z7108 u21 21) u85 85) u98 98),Z2151,Z2151⟩,⟨Z3324,(R (R Z7663 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z380,Z4550,Z380,Z380⟩,⟨(R u125 Z1508 125),(R (R Z6474 u21 21) u85 85),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2403 48),(R Z7225 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3533⟩,⟨⟨(R Z668 u69 69),Z4942,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1658 96),Z6809,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2774,(R Z7348 u89 89),Z2774,Z2774⟩,Z3774⟩,⟨⟨Z992,Z5203,Z992,Z992⟩,⟨(R Z1972 u98 98),(R (R Z6974 u21 21) u85 85),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7517 u82 82) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4334,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z6090,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z7131 u98 98) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3385,(R (R Z7694 u89 89) u98 98),Z3385,Z3385⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4614,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),Z6726,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2459 48),(R (R (R Z7251 u74 74) u98 98) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3614⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨Z1818,(R (R Z6829 u89 89) u98 98),Z1818,Z1818⟩,⟨Z2807,(R (R Z7411 u21 21) u85 85),Z2807,Z2807⟩,Z3831⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5259,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2004,Z7029,Z2004,Z2004⟩,⟨(R Z3103 u116 116),(R Z7562 u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩,(R Z4098 u107 107)⟩⟩,⟨⟨⟨Z287,Z4414,Z287,Z287⟩,⟨Z1403,(R (R (R Z6187 u21 21) u74 74) u85 85),Z1403,Z1403⟩,⟨(R u125 (R u105 Z2327 105) 125),Z7163,(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3432,(R Z7724 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4718,(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨(R u32 Z1581 32),(R Z6755 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2485 112),(R Z7297 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649⟩,⟨⟨Z772,Z5100,Z772,Z772⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z6889 u21 21) u85 85),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2869,(R (R Z7438 u89 89) u116 116),Z2869,Z2869⟩,Z3864⟩,⟨⟨(R Z1172 u21 21),Z5305,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2027,Z7055,Z2027,Z2027⟩,⟨Z3184,(R Z7594 u98 98),Z3184,Z3184⟩,Z4154⟩⟩,⟨⟨⟨Z320,Z4474,Z320,Z320⟩,⟨(R u32 Z1431 32),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2362 48),(R (R Z7191 u74 74) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R Z7838 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z622,Z4831,Z622,Z622⟩,⟨(R u32 Z1634 32),Z6777,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u49 Z2693 49),(R Z7326 u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5143,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6934 u21 21) u85 85),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2984,(R Z7496 u82 82),Z2984,Z2984⟩,Z3886⟩,⟨⟨(R u32 Z1210 32),(R Z5611 u107 107),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3262,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3262,Z3262⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨Z182,Z4286,Z182,Z182⟩,⟨(R (R Z1278 u9 9) u57 57),(R Z5887 u74 74),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u105 Z2165 105),(R (R Z7113 u21 21) u85 85),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3328,(R (R (R Z7674 u21 21) u85 85) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z389,(R Z4566 u107 107),Z389,Z389⟩,⟨(R u32 Z1521 32),(R (R Z6485 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3542⟩,⟨⟨Z676,Z4980,Z676,Z676⟩,⟨(R Z1734 u2 2),Z6814,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2778,(R Z7353 u98 98),Z2778,Z2778⟩,Z3800⟩,⟨⟨Z1002,Z5230,Z1002,Z1002⟩,⟨(R Z1976 u98 98),(R (R Z6979 u21 21) u85 85),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R (R Z3049 u107 107) u115 115) u121 121),(R (R (R Z7525 u82 82) u98 98) u116 116),(R (R (R Z3049 u107 107) u115 115) u121 121),(R (R (R Z3049 u107 107) u115 115) u121 121)⟩,Z4054⟩⟩,⟨⟨⟨Z250,Z4358,Z250,Z250⟩,⟨Z1360,(R (R Z6121 u21 21) u85 85),Z1360,Z1360⟩,⟨(R u48 Z2259 48),Z7137,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3394,(R Z7701 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z518,Z4638,Z518,Z518⟩,⟨(R u96 Z1559 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2466 48),(R (R Z7266 u74 74) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3618⟩,⟨⟨Z738,Z5068,Z738,Z738⟩,⟨Z1822,(R Z6834 u89 89),Z1822,Z1822⟩,⟨Z2823,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2823,Z2823⟩,Z3848⟩,⟨⟨(R Z1119 u21 21),Z5263,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2013,(R Z7040 u74 74),Z2013,Z2013⟩,⟨(R u125 Z3141 125),(R (R Z7570 u21 21) u85 85),(R u125 Z3141 125),(R u125 Z3141 125)⟩,Z4114⟩⟩,⟨⟨⟨Z293,Z4430,Z293,Z293⟩,⟨(R Z1408 u89 89),(R (R Z6245 u21 21) u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u125 (R u105 Z2338 105) 125),Z7168,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3437,(R Z7736 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z586,Z4734,Z586,Z586⟩,⟨(R u96 Z1601 96),(R Z6761 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121),Z7305,(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121),(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121)⟩,Z3665⟩,⟨⟨Z777,Z5116,Z777,Z777⟩,⟨Z1875,Z6897,Z1875,Z1875⟩,⟨(R Z2887 u116 116),(R (R Z7447 u98 98) u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3874⟩,⟨⟨Z1192,Z5368,Z1192,Z1192⟩,⟨(R u48 Z2032 48),Z7059,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3201,Z7603,Z3201,Z3201⟩,Z4170⟩⟩,⟨⟨⟨Z335,(R Z4490 u107 107),Z335,Z335⟩,⟨(R u96 Z1445 96),(R (R Z6404 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2376 112),(R Z7197 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3495⟩,⟨⟨Z633,Z4908,Z633,Z633⟩,⟨(R u96 Z1643 96),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2742,(R (R (R Z7333 u21 21) u85 85) u98 98),Z2742,Z2742⟩,Z3758⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5147,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1931,(R Z6954 u82 82),Z1931,Z1931⟩,⟨Z2989,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z2989,Z2989⟩,Z3986⟩,⟨⟨(R u32 Z1218 32),Z5634,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z7090 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7647 u21 21) u85 85) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4226⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26376 ok26376)
