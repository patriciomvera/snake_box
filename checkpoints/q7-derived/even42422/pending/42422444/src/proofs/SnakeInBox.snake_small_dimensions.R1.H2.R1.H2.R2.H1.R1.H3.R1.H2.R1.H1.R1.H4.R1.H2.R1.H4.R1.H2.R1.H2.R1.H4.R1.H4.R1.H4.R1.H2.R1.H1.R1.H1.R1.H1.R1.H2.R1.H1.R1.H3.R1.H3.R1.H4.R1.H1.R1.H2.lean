import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s33778 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3260771) (lf 2113546) (lf 2113546)) (node (lf 128105521160329) (lf 981883685417205790) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241755205) (lf 1157532865501102088) (lf 6241755205) (lf 6241755205)) (node (lf 13429788191944845393964) (lf 9224317869750525509644) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 25840603750411) (lf 981901280086278228) (lf 25840603750411) (lf 25840603750411)) (node (lf 12617973941) (lf 9150422822457658785832) (lf 12617973941) (lf 12617973941)) (node (lf 696403) (lf 88520753250326) (lf 696403) (lf 696403)) (node (lf 1153058410315055288) (lf 7305649325995941199894) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1677910025) (lf 9297870665461944008728) (lf 1677910025) (lf 1677910025)) (node (lf 12685107357) (lf 954863188640956470) (lf 12685107357) (lf 12685107357)) (node (lf 6107586587) (lf 1126007669787672644) (lf 6107586587) (lf 6107586587)) (node (lf 3318163) (lf 9076843004048964386842) (lf 3318163) (lf 3318163))) (node (node (lf 122606218076303) (lf 6862945485923151052828) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670170696942895236) (lf 9371909862027747311674) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1777873) (lf 9076545756577952743432) (lf 1777873) (lf 1777873)) (node (lf 3440941) (lf 9076843027138708570180) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1188972293469110281) (lf 3482023) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11068532865974057410572) (lf 7822257243650597011486) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465223) (lf 738678858970333196) (lf 5436465223) (lf 5436465223)) (node (lf 13577380161132188794928) (lf 6125012664882062114830) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113261375897743) (lf 6715326490739862650896) (lf 113261375897743) (lf 113261375897743)) (node (lf 135802505322647) (lf 9150548923247225389096) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 945844442769276954) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140443) (lf 882787997585014806) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 50029725442059) (lf 954862087250280472) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819325111) (lf 981901279079645268) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1108000967859552338) (lf 8389369947) (lf 8389369947)) (node (lf 3244303) (lf 9076680879959936892964) (lf 3244303) (lf 3244303))) (node (node (lf 1319057) (lf 1135006072613863452) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 8855419050058031251528) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 5534662810227242549260) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 1108000964973789266) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 11745419407) (lf 9298122870339612098590) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 1157562552583929868) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 8560036925811680657422) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850312) (lf 900818891184865296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 8043618180232095678508) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 1157540563961659428) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672121417788) (lf 9224480004834669281302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120407194820755) (lf 9298059816646293913624) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 7822338321638029361206) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 630578721870413832) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 9224480012531250675748) (lf 3408153) (lf 3408153))) (node (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 9372062995410194464846) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 7231817308207136849932) (lf 66527500509225) (lf 66527500509225)) (lf 3342663))) (node (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 819754099502661672) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 1157560353694859278) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310192311) (lf 9224317870850037137422) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047977422454807) (lf 9150548910053085855760) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107355) (lf 1144013273076580398) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 1157552658723962918) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 7305793443383040573466) (lf 1056893) (lf 1056893))) (node (node (lf 8117414157133615939724) (lf 6346391615862070296604) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 9298239977124063477814) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 7231817306008113594376) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 1044926380263669798) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174565) (lf 8855193846986918133790) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231051) (lf 88520753422358) (lf 5302231051) (lf 5302231051)) (node (lf 9150666052579047833768) (lf 747674511205515276) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293523)))) (node (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 6863008537417445982238) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7315496973) (lf 1044923633363648520) (lf 7315496973) (lf 7315496973)) (node (lf 17114652847) (lf 9224479999337111142412) (lf 17114652847) (lf 17114652847))) (node (node (lf 9961448981879765196810) (lf 7379382255796850196496) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 1107967980363235350) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827377979499) (lf 9076536757075279380502) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 101715094462601) (lf 7379454317788934766616) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 1116992775226589238) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 1044943976006484038) (lf 121510733439131) (lf 121510733439131)) (node (lf 3449251) (lf 9224480007033692536858) (lf 3449251) (lf 3449251))) (node (node (lf 8191075032088930599054) (lf 9371720694350722990108) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468220762757857351) (lf 9371927876426256826426) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 882780301003620360) (lf 1712289) (lf 1712289)) (node (lf 3162419) (lf 9224480030123436720196) (lf 3162419) (lf 3162419)))) (node (node (node (lf 84122371432581) (lf 3277173) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992677) (lf 9150422816960100646942) (lf 12684992677) (lf 12684992677)) (node (lf 14027448519) (lf 1157532865769537548) (lf 14027448519) (lf 14027448519)) (node (lf 16175145137) (lf 9224065669270903930894) (lf 16175145137) (lf 16175145137))) (node (node (lf 44533509398537) (lf 7895918111459421437968) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974287310998) (lf 9298239969427482083368) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151126) (lf 88521021685786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138005018534075) (lf 8560181045397803286550) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 50031738740763) (lf 1135006072345427992) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 981902378591273046) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 127554154233960) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 891802893421166628) (lf 3440913) (lf 3440913))) (node (node (lf 19596116005) (lf 7822239228152575868956) (lf 19596116005) (lf 19596116005)) (node (lf 40136939708425) (lf 9372026963314640552008) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 7748272099076415275020) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 9224480049914646020200) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155085) (lf 3244411) (lf 1155085) (lf 1155085)) (node (lf 1433743) (lf 9371927861033094037534) (lf 1433743) (lf 1433743)) (node (lf 14027448465) (lf 747686058359308302) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 7305793436785970806798) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161240211) (lf 7379517363785671557136) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 8043699245025388494892) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 141298250907684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243728959) (lf 7748371185964799000602) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 981871590655615122) (lf 7896134288639582126104) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548449) (lf 7896134305132256542774) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 6124958618387998687240) (lf 6376087583) (lf 6376087583)) (node (lf 3195163) (lf 882796793678037030) (lf 3195163) (lf 3195163))) (node (node (lf 161631833489447) (lf 8855419025868775440412) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035269) (lf 9371927891819419615318) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 693631315676971020) (lf 128108608430249) (lf 128108608430249)) (lf 3195211))) (node (node (node (lf 774704907479523460) (lf 107214464548888) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686313) (lf 1080962877890625576) (lf 11879686313) (lf 11879686313)) (node (lf 120410819158163) (lf 1157509776696098838) (lf 120410819158163) (lf 120410819158163)) (node (lf 9150697582724241866934) (lf 1125977980356362254) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118207768879251) (lf 7379400274593406222360) (lf 118207768879251) (lf 118207768879251)) (node (lf 16845889723) (lf 9297996778346138517550) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 1157560355305472038) (lf 14564368585) (lf 14564368585)) (node (lf 2105597) (lf 9076680874462378754074) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870935) (lf 6862900449926877265948) (lf 34636696870935) (lf 34636696870935)) (node (lf 178126521434181) (lf 9372080996614564446262) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 9076491713382424199176) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 1125991174495895590) (lf 3260709) (lf 3260709))) (node (node (lf 57727112224777) (lf 9371720695450234617886) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181393999) (lf 141303753916449) (lf 7181393999) (lf 7181393999)) (node (lf 1007723) (lf 7748515293456293724172) (lf 1007723) (lf 1007723)) (lf 3539287)))) (node (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 12483674284) (lf 8043600158137004769310) (lf 12483674284) (lf 12483674284)) (node (lf 114912724033677) (lf 1107974028146950152) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654084739246) (lf 7231799294908138962958) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 96217938927759) (lf 5829873768000938803216) (lf 96217938927759) (lf 96217938927759)) (node (lf 7986405415) (lf 9371846801737359360040) (lf 7986405415) (lf 7986405415)) (node (lf 120960574963908) (lf 738678859909857306) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727732002875) (lf 7748380190965030502422) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 972878685320454294) (lf 9297915701458217795608) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341815) (lf 981886985428484154) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 1107994370789785670) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 837768497206870044) (lf 1318945) (lf 1318945)) (node (lf 179226167328839) (lf 9372062984415078187066) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990885) (lf 9076689871766028861448) (lf 1990885) (lf 1990885)) (node (lf 3309875) (lf 1044943972449714246) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 9371846796239801221150) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 1044912086343491596) (lf 14966972559) (lf 14966972559)) (node (lf 16577880275) (lf 7748371179367729233934) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 810740301567426576) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 918833291573428268) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1107970179386490906) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135045111048782010) (lf 8560235088593331830806) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10404369013426366930954) (lf 8043600154838469885976) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9371806279240076607646) (lf 1135043457619820664) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853197) (lf 135250735710316) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 945846088949710884) (lf 3178773) (lf 3178773))) (node (node (lf 125905692598437) (lf 7600896313666168111132) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 9150539935839179931724) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892519) (lf 9224011624975863758860) (lf 1892519) (lf 1892519)) (lf 3227973))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 7379472340983537303592) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 891801246435426318) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537855774774) (lf 9076680867865308987406) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 18522734616) (lf 9371765723749927010320) (lf 18522734616) (lf 18522734616)) (node (lf 9150418326558640242840) (lf 9371900847131911159852) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798001593970114710) (lf 1157562554194542628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093889002893308837950) (lf 9224110711864247484442) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1286173) (lf 8855419023669752184856) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 9298113876334496874550) (lf 2105529) (lf 2105529)) (node (lf 6375989279) (lf 639585921125171208) (lf 6375989279) (lf 6375989279)) (node (lf 3326235) (lf 8560181054193896308774) (lf 3326235) (lf 3326235))) (node (node (lf 127005875364007) (lf 9298239962830412316700) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769540) (lf 9150666044325327929434) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 7305649320498383061004) (lf 136905372803273) (lf 136905372803273)) (lf 3342667))) (node (node (node (lf 918828892453707908) (lf 117660831875158) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686377) (lf 7896026211044618059816) (lf 16174686377) (lf 16174686377)) (node (lf 8043744303020015894674) (lf 882794047717539862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147497) (lf 7231817313704694988822) (lf 8121147497) (lf 8121147497))) (node (node (lf 118209782145171) (lf 810734804546076696) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 8043708253324154880046) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 945863684692525124) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 891797395863027738) (lf 3187075) (lf 3187075))) (node (node (lf 34636696838159) (lf 7822131141761518780444) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377215173) (lf 8043699252721969889338) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827033) (lf 7748371176069194350600) (lf 1827033) (lf 1827033)) (node (lf 3211559) (lf 891820485607211076) (lf 3211559) (lf 3211559))) (node (node (lf 92919941079177) (lf 9297942726354516951070) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188972620) (lf 725157614459142152) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 59930564993069) (lf 9224254819355742208012) (lf 59930564993069) (lf 59930564993069)) (lf 3440993)))) (node (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 1523886) (lf 9371765731446508404766) (lf 1523886) (lf 1523886)) (node (lf 120960239378572) (lf 725157614727577612) (lf 120960239378572) (lf 120960239378572)) (node (lf 1974385) (lf 675618016679084046) (lf 1974385) (lf 1974385))) (node (node (lf 95668115996815) (lf 8043483056850111528976) (lf 95668115996815) (lf 95668115996815)) (node (lf 93696104730989123407757334) (lf 8855364989270316662824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 882794047985975322) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243499579) (lf 9224119716864478986262) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 17044376608779) (lf 8043564126041450856472) (lf 17044376608779) (lf 17044376608779)) (node (lf 8523341879) (lf 1117004869854494796) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967399051418) (lf 1044950573076250706) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))) (node (node (lf 270353) (lf 954862087518715932) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 9150512912042392404040) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990851) (lf 9224416946743304585224) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 9224480031222948347974) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900812294652502148) (lf 3408249) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702671) (lf 9298086841542593069086) (lf 11879702671) (lf 11879702671)) (node (lf 5436448841) (lf 88520082161676) (lf 5436448841) (lf 5436448841)) (node (lf 204517485248596) (lf 9224110705267177717774) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 114908697059469) (lf 7527046280379342618640) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639529) (lf 7822239236948668891180) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 747687708901818404) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615677) (lf 1044917584170647574) (lf 8389615677) (lf 8389615677))) (node (node (lf 120407194837147) (lf 8043618169236979400728) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 9297996782744185028662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 1157562559697469558) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 9076843009546522525732) (lf 3211543) (lf 3211543))) (node (node (lf 125906229502117) (lf 9150422815860589019164) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 9150666036628746534988) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 7748308127873434304524) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 9887797121270329483274) (lf 3473789) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703085) (lf 8043564134837543878696) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 1157552657113350158) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672183) (lf 9076689875064563744782) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836387863) (lf 9150503874056812068880) (lf 47830836387863) (lf 47830836387863)) (node (lf 8254906427) (lf 9298276000423524368428) (lf 8254906427) (lf 8254906427)) (node (lf 5973385241) (lf 1157533967026012198) (lf 5973385241) (lf 5973385241)) (node (lf 140204310257855) (lf 8560036932408750424090) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 121506572230797) (lf 9150666008041444212760) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445588753034933305504) (lf 9150548930943806783542) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 6124994647185017716744) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 8560235097389424853030) (lf 3473693) (lf 3473693))) (node (node (lf 126456052383911) (lf 6862945487022662680606) (lf 126456052383911) (lf 126456052383911)) (node (lf 8560262142083443769480) (lf 9372081016405773746266) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 7231871351402665394188) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162451))) (node (node (node (lf 25839664226315) (lf 981891933365026870) (lf 25839664226315) (lf 25839664226315)) (node (lf 2506810) (lf 7379535391378320605224) (lf 2506810) (lf 2506810)) (node (lf 1744981) (lf 945844442500841494) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 693636813235109910) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 963870386017198226) (lf 7526983234382605828120) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107757) (lf 9150666020136072118318) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 107762944933956) (lf 67626206978075) (lf 67626206978075)) (node (lf 3252619) (lf 945840591391571994) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550798350) (lf 9150296715071022415900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125907840311429) (lf 9298086856935755857978) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810649) (lf 7305658325498614562824) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 945863681135755332) (lf 3424553) (lf 3424553))) (node (node (lf 128105521160359) (lf 918833290633904158) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246157188972554) (lf 738678858701897736) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 68726792233005) (lf 9224263826554996965388) (lf 68726792233005) (lf 68726792233005)) (lf 3539297))))) (node (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 1080962877219536926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7315497029) (lf 891801246032773128) (lf 7315497029) (lf 7315497029)) (node (lf 17114734799) (lf 1044912086612508684) (lf 17114734799) (lf 17114734799))) (node (node (lf 43432789794827) (lf 5829855753602429288464) (lf 43432789794827) (lf 43432789794827)) (node (lf 12349513892) (lf 9297996775047603634216) (lf 12349513892) (lf 12349513892)) (node (lf 696389) (lf 141297311383574) (lf 696389) (lf 696389)) (node (lf 9445854497302006923448) (lf 7748371183765775745046) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3825410057) (lf 9371657641756916432920) (lf 3825410057) (lf 3825410057)) (node (lf 16980091067) (lf 963870387895713846) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 1157562556342026308) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326211) (lf 9224416956638909235226) (lf 3326211) (lf 3326211))) (node (node (lf 105014031999119) (lf 7379454319987958022172) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 8855419042361449857082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105561) (lf 9224119709167897591816) (lf 2105561) (lf 2105561)) (node (lf 3457325) (lf 9224416979728653418564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188989885655154697) (lf 3506545) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 90673421238059478307602444) (lf 7896044219945569435678) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989319) (lf 1157515273583230988) (lf 6375989319) (lf 6375989319)) (node (lf 13577380161131920359472) (lf 7231817309306648477710) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1187857) (lf 6862900443329807499280) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 9150566937645734903848) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 1157540563290570778) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067229403) (lf 9076680872263355498518) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 50031738724379) (lf 963869286505037848) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1080980470881976404) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 1157560358258262098) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 9224254832549881741348) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 6863008536317934354460) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 9150566955237920948296) (lf 44535120453701) (lf 44535120453701)) (node (lf 127558718357668) (lf 5682236762817187397644) (lf 127558718357668) (lf 127558718357668)) (node (lf 3440961) (lf 1126015363751706706) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1812062219) (lf 3539321) (lf 1812062219) (lf 1812062219)) (node (lf 1433767) (lf 8855419026968287068190) (lf 1433767) (lf 1433767)) (node (lf 14027448525) (lf 725162012908371982) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 747675610717143054) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252833928) (lf 927840488949137424) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 7527172396562072010796) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 1044925284308811812) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606779068) (lf 6125057707475405668378) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120409073901723) (lf 8043699234030272217112) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 7896125297933001785398) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 9076428662987640897544) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 7305793449980110340134) (lf 3424537) (lf 3424537))) (node (node (lf 30239724216359) (lf 8043699236229295472668) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 9298140914424935563348) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098120) (lf 7305604284502109274124) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424585))) (node (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702697) (lf 900818892795478056) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 1125988427059118094) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363734) (lf 1044913186124136462) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1252047979033067543) (lf 9371909838938003128336) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845873339) (lf 7896026214343152943150) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 91270270517286) (lf 14564384969) (lf 14564384969)) (node (lf 1056889) (lf 7748515301152875118618) (lf 1056889) (lf 1056889))) (node (node (lf 990895282853224588) (lf 6420178592157042720796) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 46734412161093) (lf 9372026953419035902006) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 7748326140072920563720) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 9076843010646034153510) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 6862963501421172195358) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181393997) (lf 88521021857818) (lf 7181393997) (lf 7181393997)) (node (lf 9150666052578913616040) (lf 9076545758776975998988) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342675)))) (node (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 7527091324072197799966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59929625468997) (lf 1157552656710696968) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503843503) (lf 5682272792713718054926) (lf 15503843503) (lf 15503843503))) (node (node (lf 9961593097067841052682) (lf 7895891089861657165840) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825655847) (lf 7896107275837910876200) (lf 3825655847) (lf 3825655847)) (node (lf 990910679573217476) (lf 1157560354231730198) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827377979483) (lf 9224110709665224228886) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119307280507017) (lf 7895963151853741735960) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 1135007173736103990) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139035) (lf 1157552660871446598) (lf 138003542139035) (lf 138003542139035)) (node (lf 3482023) (lf 7231871364596804927524) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104918) (lf 6862972507520915324956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762757857351) (lf 9150666026733141884986) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 9076680864566774104072) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195187) (lf 8560235114981610897478) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110510650499205) (lf 3309941) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611185293) (lf 9297996769550045495326) (lf 11611185293) (lf 11611185293)) (node (lf 14027448463) (lf 891801246301208588) (lf 14027448463) (lf 14027448463)) (node (lf 16174948529) (lf 6125057700878335901710) (lf 16174948529) (lf 16174948529))) (node (node (lf 82208726765350394861289480) (lf 8043492064049366286352) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1107986675685179542) (lf 9372026945722454507560) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103367511432038939215052822) (lf 141297579819034) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663513306) (lf 891795196839772182) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50031738707979) (lf 7379517368183718068248) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325175) (lf 1135026964945403994) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 141302814310504) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 9076689887159191650340) (lf 3457297) (lf 3457297))) (node (node (lf 19596148773) (lf 9150404801462079504412) (lf 19596148773) (lf 19596148773)) (node (lf 57729796874311) (lf 9298276015816687157320) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 8559928838321111941132) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1126035154961088620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 15944059559947) (lf 3277179) (lf 15944059559947) (lf 15944059559947)) (node (lf 105015105872015) (lf 9298239963929923944478) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 1157516373229092878) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537923154006) (lf 7748515294555805351950) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 115459056910483) (lf 7822239221555506102288) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416524441) (lf 8855355984270085161004) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571222) (lf 1107975679092113444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093889002893577470046) (lf 8560027925209495666714) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 981886983952629915) (lf 8043708241229526974488) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 9150512902146787754038) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 7231763262812585050120) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 9076680881059448520742) (lf 3244315) (lf 3244315))) (node (node (lf 161631833538599) (lf 9150566931048665137180) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455598217) (lf 9150666042126304673878) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 9076491715581447454732) (lf 136904835899593) (lf 136904835899593)) (lf 3244363))) (node (node (node (lf 918820095555379332) (lf 107214464598046) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686289) (lf 1116991674909655080) (lf 11879686289) (lf 11879686289)) (node (lf 120410953375891) (lf 738678859641421846) (lf 120410953375891) (lf 120410953375891)) (node (lf 9372063017957162926262) (lf 9224480000436622770190) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118208171548823) (lf 8043483061248158040088) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001528610971) (lf 9371783754641110941742) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 1125991177113255974) (lf 16711885013) (lf 16711885013)) (node (lf 2105593) (lf 9224254827052323602458) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870927) (lf 7379409283991684235292) (lf 34636696870927) (lf 34636696870927)) (node (lf 178126521466949) (lf 8043681238323460374586) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056857) (lf 6125057697579801018376) (lf 1056857) (lf 1056857)) (node (lf 3309861) (lf 9224480013630762303526) (lf 3309861) (lf 3309861))) (node (node (lf 89464347826477860678582280) (lf 810743601041883166) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6107553803) (lf 141304022384673) (lf 6107553803) (lf 6107553803)) (node (lf 68727060930667) (lf 8560172032700990390284) (lf 68727060930667) (lf 68727060930667)) (lf 3318163)))) (node (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 12483674284) (lf 8855256897381701435422) (lf 12483674284) (lf 12483674284)) (node (lf 121509793800333) (lf 1157560353292206088) (lf 121509793800333) (lf 121509793800333)) (node (lf 131956832059566) (lf 7305586271203111387150) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 113810124972175) (lf 810733704497561616) (lf 113810124972175) (lf 113810124972175)) (node (lf 7986405399) (lf 8855355982071061905448) (lf 7986405399) (lf 7986405399)) (node (lf 120960776315076) (lf 1157515274522755098) (lf 120960776315076) (lf 120960776315076)) (node (lf 68727731871803) (lf 8560036930209727168534) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7969822190145161576584) (lf 7527046284777389129752) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 954873084245606472) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051474) (lf 1157560357452955718) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211529) (lf 747687705345048612) (lf 3211529) (lf 3211529))) (node (node (lf 270367) (lf 900818891990171676) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 9372080998813587701818) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 9224317867551502254088) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 9076843028238220197958) (lf 3326259) (lf 3326259)))) (node (node (node (lf 756688309946753156) (lf 3277175) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1360121175547961358) (lf 7822338308443889827870) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 999913480378695822) (lf 1044923633632083980) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846315731) (lf 8560027918612425900046) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 6715371526736136437776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 954862088592457772) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 1157560354500165658) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052310303523002) (lf 945838392368316438) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10404369013426501148682) (lf 9150404799263056248856) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516153) (lf 1144052855897833596) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 141303753916524) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 9076743930354720194596) (lf 3277077) (lf 3277077))) (node (node (lf 99517145063557) (lf 7896044218846057807900) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877768) (lf 9298113888429124780108) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781959) (lf 5682272791614206427148) (lf 16577781959) (lf 16577781959)) (lf 3260741))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 7527046293573482151976) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 945844441963970574) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672243) (lf 9224254820455253835790) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 18522734620) (lf 8043618164838932889616) (lf 18522734620) (lf 18522734620)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 882796797234806822) (lf 5973401685) (lf 5973401685)) (node (lf 17114816759) (lf 7231871359099246788634) (lf 17114816759) (lf 17114816759))) (node (node (lf 1946378253) (lf 9150566928849641881624) (lf 1946378253) (lf 1946378253)) (node (lf 1450145) (lf 9371900852629469298742) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 9076437670186895654920) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 891803992932794406) (lf 3375389) (lf 3375389))) (node (node (lf 100067236446375) (lf 6420223629252828135454) (lf 100067236446375) (lf 100067236446375)) (node (lf 7969930299079227113608) (lf 9298239996915272777818) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 7748371178268217606156) (lf 136905372803241) (lf 136905372803241)) (lf 3391821))) (node (node (node (lf 7527046286980976582788) (lf 136352529547384) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686353) (lf 8855256902879259574312) (lf 16174686353) (lf 16174686353)) (node (lf 8929188018558074372242) (lf 1157532866440626198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147481) (lf 7305604289999667413014) (lf 8121147481) (lf 8121147481))) (node (node (lf 118209782210711) (lf 6715326495137909162008) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 8855401021365870575662) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1157540566109143108) (lf 16711884953) (lf 16711884953)) (node (lf 3195139) (lf 9076689881661633511450) (lf 3195139) (lf 3195139))) (node (node (lf 52228882882575) (lf 7895918118056491204636) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111478853765) (lf 9298077849736501100602) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 738665112927502344) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 9076689904751377694788) (lf 3260711) (lf 3260711))) (node (node (lf 128104447402149) (lf 819754098831573022) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486237360290627594) (lf 725162012505718792) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 68727060930637) (lf 8560181039900245147660) (lf 68727060930637) (lf 68727060930637)) (lf 3473761)))) (node (node (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 7379535385880762466334) (lf 1417261) (lf 1417261)) (node (lf 120960037978252) (lf 725162012774154252) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129722695761) (lf 9076473702282449567758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113260302041231) (lf 9371648630159615164432) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802102669479) (lf 9150512894450206359592) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1157532866709061658) (lf 65426915254295) (lf 65426915254295)) (node (lf 67627146502203) (lf 7305793441184017317910) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 32437673631771) (lf 819754098428919832) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 1135019268364009548) (lf 4228243487) (lf 4228243487)) (node (lf 1126020867820241050) (lf 1157552661676752978) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244301) (lf 7748515306650433257508) (lf 3244301) (lf 3244301))) (node (node (lf 1319071) (lf 981883685282988060) (lf 1319071) (lf 1319071)) (node (lf 1035941177416278210) (lf 9298086864632337252424) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 133056343867586) (lf 1107960283043561480) (lf 133056343867586) (lf 133056343867586)) (node (lf 3522875) (lf 1044950569519480914) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900812294652559497) (lf 3424633) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1450159) (lf 9371900839435329765406) (lf 1450159) (lf 1450159)) (node (lf 7583965261) (lf 141296640294924) (lf 7583965261) (lf 7583965261)) (node (lf 24965513336) (lf 7231871352502177021966) (lf 24965513336) (lf 24965513336))) (node (node (lf 97316511015049) (lf 9371720687753653223440) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639513) (lf 7896026213243641315372) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 882795697723179044) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732019261) (lf 9224416954439885979670) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 102814874558611) (lf 7822320290746845429784) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564861) (lf 8855337975369133785142) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 5239505895649074839560) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 9224416962136467374116) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284316102788) (lf 9297996768450533867548) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128106595147973) (lf 9298239989218691383372) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 675616917167456268) (lf 66528037642313) (lf 66528037642313)) (lf 3211591))) (node (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670225) (lf 8855220874082240544808) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846528083) (lf 88520216379406) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775308983) (lf 8560235084195285319694) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447000599) (lf 9298077826646756917264) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450011) (lf 900818893198131246) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 945847192018108454) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 747682207786909722) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 121508719730843) (lf 9298239960631389061144) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 9298122883533751631926) (lf 1614019) (lf 1614019)) (node (lf 14967038159) (lf 8559964864919107715080) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 945847188461338662) (lf 3490077) (lf 3490077))) (node (node (lf 126456052433063) (lf 7379454321087469649950) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560262142083443753096) (lf 9298276037806919712880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 7305658327697637818380) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195219))) (node (node (node (lf 25840603766799) (lf 1144021519950659638) (lf 25840603766799) (lf 25840603766799)) (node (lf 20535787574) (lf 7600896320263237877800) (lf 20535787574) (lf 20535787574)) (node (lf 6241820755) (lf 1157540563022135318) (lf 6241820755) (lf 6241820755)) (node (lf 136905775456441) (lf 9076491721079005593622) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870386419859607) (lf 7895918115857467949080) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 9372062977818008420398) (lf 8389107741) (lf 8389107741)) (node (lf 6376087635) (lf 141300398391364) (lf 6376087635) (lf 6376087635)) (node (lf 3260675) (lf 9076743924857162055706) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550765582) (lf 9297870667660967264284) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172896167502018) (lf 9371873833230728282170) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810641) (lf 7748380183268449107976) (lf 1810641) (lf 1810641)) (node (lf 3506473) (lf 9076743947946906239044) (lf 3506473) (lf 3506473))) (node (node (lf 128104447402121) (lf 927840489888661534) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 747686057956655112) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 8560235083095773691916) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3162467))))) (node (node (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 1116991674238566430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167947789) (lf 945844441561317384) (lf 5167947789) (lf 5167947789)) (node (lf 17114734767) (lf 1107962482066817036) (lf 17114734767) (lf 17114734767))) (node (node (lf 43433863536651) (lf 6198790635077291409424) (lf 43433863536651) (lf 43433863536651)) (node (lf 12617949348) (lf 9371783751342576058408) (lf 12617949348) (lf 12617949348)) (node (lf 119311307530437) (lf 1107967979624341526) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058409375531192) (lf 8560027923010472411158) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5972893705) (lf 810740302104297496) (lf 5972893705) (lf 5972893705)) (node (lf 12685058221) (lf 981884786405228598) (lf 12685058221) (lf 12685058221)) (node (lf 8255135771) (lf 945864784204152902) (lf 8255135771) (lf 8255135771)) (node (lf 3350935) (lf 1107970178648211482) (lf 3350935) (lf 3350935))) (node (node (lf 122606218043535) (lf 8855193845887406506012) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 7305793433487435923464) (lf 1777825) (lf 1777825)) (node (lf 3506477) (lf 1107993268392394820) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188989886728896521) (lf 3539313) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686309) (lf 8043618172535514284062) (lf 11879686309) (lf 11879686309)) (node (lf 5302181903) (lf 747686058225090572) (lf 5302181903) (lf 5302181903)) (node (lf 111225898279994892218925104) (lf 7748326143371455447054) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9346855575561) (lf 7379409277394614468624) (lf 9346855575561) (lf 9346855575561)) (node (lf 855785096552431766) (lf 9298140890235679752232) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65427317907479) (lf 1044923634571608090) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578857147) (lf 9224254824853300346902) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 32437673615371) (lf 981883685014552600) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325087) (lf 1135023666410520660) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1126015366369067090) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 7748524313849688014884) (lf 3326223) (lf 3326223))) (node (node (lf 160531650773029) (lf 7379517370382741323804) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166964805) (lf 9150666034429723279432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908967) (lf 6124958620587021942796) (lf 1908967) (lf 1908967)) (node (lf 3473729) (lf 9224480037820018114642) (lf 3473729) (lf 3473729)))) (node (node (node (lf 122891) (lf 3187075) (lf 122891) (lf 122891)) (node (lf 12819226767) (lf 9150566932148176764958) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 725164211931660302) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 9076545759876487626766) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10403111059) (lf 954862086713409552) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 9150485875051465343020) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 1157552658589745188) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468700348) (lf 7231862351899992031258) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 120409073868947) (lf 9150503878454858579992) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548473) (lf 9150503894947532996662) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 5534662808028219293704) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 7748515307749944885286) (lf 3490073) (lf 3490073))) (node (node (lf 1324087980348211239) (lf 9371900838335818137628) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125705) (lf 9371927890719907987540) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551554600) (lf 7748326142271943819276) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539273))) (node (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702673) (lf 927840490559750184) (lf 11879702673) (lf 11879702673)) (node (lf 118211795902611) (lf 1157562552718147598) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957968363702) (lf 9076842997451894620174) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1252047979033116695) (lf 5829873772398985314328) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001394393243) (lf 9150404811357684154414) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 141298385125414) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 8560172040397571784730) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 810734804814512156) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 9298276005921082507318) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 8559982879317617229832) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 9224416963235979001894) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107537419) (lf 141301337702433) (lf 6107537419) (lf 6107537419)) (node (lf 8255283307) (lf 9224119711366920847372) (lf 8255283307) (lf 8255283307)) (lf 3359063)))) (node (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 7600878300367170224158) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 88519813726216) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114456239) (lf 6051207674188580175886) (lf 17114456239) (lf 17114456239))) (node (node (lf 9961593105863934074890) (lf 8043465042451602014224) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4228309031) (lf 8043681228427855724584) (lf 4228309031) (lf 4228309031)) (node (lf 120960776315090) (lf 1125988427595989014) (lf 120960776315090) (lf 120960776315090)) (node (lf 69827377979451) (lf 7231871356900223533078) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 828750302635278472) (lf 8043537104443686584344) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091053) (lf 1144014372990861366) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 108862456561734) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104910) (lf 7379481341585722294300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630408775) (lf 9298239979323086733370) (lf 179225630408775) (lf 179225630408775)) (node (lf 2900074) (lf 9224254817156718952456) (lf 2900074) (lf 2900074)) (node (lf 3227955) (lf 945864780647383110) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110511187435657) (lf 3342709) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992653) (lf 9371783745845017919518) (lf 12684992653) (lf 12684992653)) (node (lf 14966972615) (lf 945844441829752844) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011328954544) (lf 7231862345302922264590) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 82209907356971112272592904) (lf 9297870661063897497616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651826838) (lf 9298275998224501112872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1107970178647597082) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663513274) (lf 9076689879462610255894) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10404224882845128286218) (lf 7527091320773662916632) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819226783) (lf 1135039059573309552) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1157560359734657128) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 9224263839749136498724) (lf 3490065) (lf 3490065))) (node (node (lf 99517413531813) (lf 9371765730346996776988) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 9372062992111659581512) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023655) (lf 639588120148426764) (lf 2023655) (lf 2023655)) (lf 3178821))) (node (node (node (lf 42333143932939) (lf 3309947) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745419407) (lf 9298275992726942973982) (lf 11745419407) (lf 11745419407)) (node (lf 16174948557) (lf 882794047180668942) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923153974) (lf 8560172033800502018062) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 5704491033) (lf 7896026197850478526480) (lf 5704491033) (lf 5704491033)) (node (lf 16711622825) (lf 9150503889449974857772) (lf 16711622825) (lf 16711622825)) (node (lf 9076770979996205891734) (lf 1157560355171254308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186634616894) (lf 738675008532152346) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981886983818403986) (lf 8043744270026546003992) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515697) (lf 9371873831031705026614) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 7748272096877392019464) (lf 8523604055) (lf 8523604055)) (node (lf 3277083) (lf 9224254833649393369126) (lf 3277083) (lf 3277083))) (node (node (lf 100617059377319) (lf 9298140883638609985564) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 9298239994716249522262) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 6125057699778824273932) (lf 136904835899561) (lf 136904835899561)) (lf 3260747))) (node (node (node (lf 918828891648401540) (lf 107214598996022) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686381) (lf 7379517376979811090472) (lf 16174686381) (lf 16174686381)) (node (lf 133605092909203) (lf 747686058896179222) (lf 133605092909203) (lf 133605092909203)) (node (lf 9372058511608756486326) (lf 6051225692985136201750) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782161559) (lf 9371648634557661675544) (lf 118209782161559) (lf 118209782161559)) (node (lf 16845856923) (lf 8855337970971087274030) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 1157562554328760358) (lf 14564368537) (lf 14564368537)) (node (lf 2105585) (lf 7748524308352129875994) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915343) (lf 7526983236581629083676) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 8855337977568157040698) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194915959185433296928) (lf 7231862342004387381256) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 7748524331441874059332) (lf 3326245) (lf 3326245))) (node (node (lf 89464347826477860678565896) (lf 6862972508620426952734) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7181295627) (lf 725156514947497992) (lf 7181295627) (lf 7181295627)) (node (lf 68726792478797) (lf 882782500026875916) (lf 68726792478797) (lf 68726792478797)) (lf 3375457)))) (node (node (node (node (lf 882795696314450053) (lf 3309933) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1425580) (lf 9150404802561591132190) (lf 1425580) (lf 1425580)) (node (lf 120960239378628) (lf 1125988426656464904) (lf 120960239378628) (lf 120960239378628)) (node (lf 139654084542638) (lf 7748308128972945932302) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113811198713999) (lf 6862891436130552741904) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638307581975) (lf 9150503887250951602216) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 747686059164614682) (lf 1761367) (lf 1761367)) (node (lf 69827243630683) (lf 747680008763654166) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 972878685320454280) (lf 9371720692151699734552) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 954875283268862028) (lf 8523341883) (lf 8523341883)) (node (lf 999920078253867162) (lf 1126008769299300422) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 9076545771971115532324) (lf 3293449) (lf 3293449))) (node (node (lf 270365) (lf 918833290499686428) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 9150503904843137646664) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 1044909887589253128) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 9224416980828165046342) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900803498022609028) (lf 3309943) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142112670088899641358) (lf 8043699237328807100446) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965263) (lf 1044912088021794828) (lf 7583965263) (lf 7583965263)) (node (lf 137455464243410) (lf 738668411462385678) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 79724190736521) (lf 7379454313390888255504) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 1080962878159061036) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 1125988427864424474) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 9076743922658138800150) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769747) (lf 9371765728147973521432) (lf 87421711769747) (lf 87421711769747)) (node (lf 516145) (lf 7896044233139708969014) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 137449758998636) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 9224317882944665042980) (lf 3293461) (lf 3293461))) (node (node (lf 125905424130181) (lf 8043618171436002656284) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135754527527676485861384) (lf 8855419052257054507084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 6124994649384040972300) (lf 16577781927) (lf 16577781927)) (lf 3293509))) (node (node (node (lf 9887652997286160605194) (lf 3416479) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288703017) (lf 7822194198753371848744) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 1157540562485264398) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538391) (lf 7748524301755060109326) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1237015) (lf 7822320286348798918672) (lf 1237015) (lf 1237015)) (node (lf 8254890043) (lf 8855419034664868462636) (lf 8254890043) (lf 8254890043)) (node (lf 5973401673) (lf 1157532867514368038) (lf 5973401673) (lf 5973401673)) (node (lf 17114816703) (lf 7305658335394219212826) (lf 17114816703) (lf 17114816703))) (node (node (lf 85837127663781805736280076) (lf 9298140881439586730008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 8043744286519220420662) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 9224011622776840503304) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 9076689888258703278118) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981531660455) (lf 810740302506950686) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560226109437932765320) (lf 9298276025712291807322) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 738667311950757900) (lf 132506789159081) (lf 132506789159081)) (lf 3490125))) (node (node (node (lf 1171471) (lf 138551552802940) (lf 1171471) (lf 1171471)) (node (lf 20535787574) (lf 9150404808059149271080) (lf 20535787574) (lf 20535787574)) (node (lf 8929206032956583854226) (lf 891801246972297238) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147449) (lf 7748326147769501958166) (lf 8121147449) (lf 8121147449))) (node (node (lf 819742003801809042) (lf 6862900447727854010392) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107771) (lf 9150548926545760272430) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1044942876494856260) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 9224263834251578359834) (lf 3219847) (lf 3219847))) (node (node (lf 52231030431767) (lf 8043492070646436053020) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907571875973) (lf 8043708259921224646714) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105567) (lf 9076536749378697986056) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 9224263857341322543172) (lf 3309863) (lf 3309863))) (node (node (lf 97318121824393) (lf 837768497341087774) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246156383649802) (lf 725164211529007112) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 68727060930605) (lf 891789699281633292) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)))) (node (node (node (node (lf 40134926016521) (lf 3441009) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723173) (lf 7527109338470707314718) (lf 59927477723173) (lf 59927477723173)) (node (lf 990906280989720716) (lf 725164211797442572) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129722695729) (lf 9224047654872394416142) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113261375783055) (lf 6198817656675055681552) (lf 113261375783055) (lf 113261375783055)) (node (lf 135802102669463) (lf 9298086847040151207976) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470535) (lf 891801247240732698) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946297033705294348346) (lf 7748515298953851863062) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50029859676187) (lf 900818891721736216) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 1144026467618766924) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331868826) (lf 115459526328402) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293453) (lf 8560172045895129923620) (lf 3293453) (lf 3293453))) (node (node (lf 1319069) (lf 1080962877085319196) (lf 1319069) (lf 1319069)) (node (lf 1035945575462789314) (lf 8855401035659521736776) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 1125974681821478920) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 9076843034835289964626) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 11879702695) (lf 8043744273325080887326) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 1107974028415385612) (lf 7583965257) (lf 7583965257)) (node (lf 24965480532) (lf 7305658328797149446158) (lf 24965480532) (lf 24965480532))) (node (node (lf 114908697043081) (lf 8043564121643404345360) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639157) (lf 9150404810258172526636) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 891802896977936420) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389501021) (lf 1107967979624955926) (lf 8389501021) (lf 8389501021))) (node (node (lf 120407060603027) (lf 7896107267041817853976) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564857) (lf 9150485880549023481910) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 6124949611188743929864) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 1107975676206350372) (lf 3293463) (lf 3293463))) (node (node (lf 1026919682362613892) (lf 9371783744745506291740) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 110514274869385) (lf 9298276018015710412876) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 6051225687487578062860) (lf 66528037642281) (lf 66528037642281)) (lf 3260743))) (node (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703081) (lf 9297942731852075089960) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 141296774512654) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310421687) (lf 945833994321805326) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 8043708236831480463376) (lf 47832447049751) (lf 47832447049751)) (node (lf 8254873627) (lf 981883686490947630) (lf 8254873627) (lf 8254873627)) (node (lf 5973286937) (lf 1157540564095877158) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 9076545766473557393434) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489084556) (lf 9298275989428408090648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 9298140897932261146678) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 6051225685288554807304) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 9076743931454231822374) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 7895963155152276619294) (lf 1384489) (lf 1384489)) (node (lf 6107553869) (lf 88519813898248) (lf 6107553869) (lf 6107553869)) (node (lf 8855486620552901755048) (lf 7748380185467472363532) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227987))) (node (node (node (lf 43432789811215) (lf 954875284275494988) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 8043618178033072422952) (lf 103366442524836) (lf 103366442524836)) (node (lf 5704933445) (lf 1044923634303172630) (lf 5704933445) (lf 5704933445)) (node (lf 136905775325369) (lf 6125057705276382412822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963870386419851410) (lf 8043492068447412797464) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107381) (lf 918834391621926966) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 1107993271278157892) (lf 67626341195803) (lf 67626341195803)) (node (lf 3285391) (lf 9224317877447106904090) (lf 3285391) (lf 3285391))) (node (node (lf 87421577519247) (lf 9371657643955939688476) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 8043744288718243676218) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105565) (lf 8560036922513145774088) (lf 2105565) (lf 2105565)) (node (lf 3522857) (lf 9224317900536851087428) (lf 3522857) (lf 3522857))) (node (node (lf 101716168319113) (lf 954862087652933662) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448837) (lf 1157516372826439688) (lf 5436448837) (lf 5436448837)) (node (lf 13429788193594314407980) (lf 945832894810177548) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195235))))) (node (node (node (node (node (lf 13020315780) (lf 3178857) (lf 13020315780) (lf 13020315780)) (node (lf 8560081976655523119240) (lf 1135006072748081182) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7315628109) (lf 1157540562082611208) (lf 7315628109) (lf 7315628109)) (node (lf 16174932143) (lf 1125976880844734476) (lf 16174932143) (lf 16174932143))) (node (node (lf 43433863667727) (lf 810731505474273296) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 7600959370658021179432) (lf 103366442524836) (lf 103366442524836)) (node (lf 121510330785989) (lf 1107974029086474262) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 738672809508896790) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 6715371531134182948888) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 1080963978207559734) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1157540566243360838) (lf 138003542139091) (lf 138003542139091)) (node (lf 3416479) (lf 1125984577426128922) (lf 3416479) (lf 3416479))) (node (node (lf 7010483411371519295630) (lf 7527046286976412385308) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 47834058006599) (lf 9298140900131284402234) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 7748515291257270468616) (lf 2105553) (lf 2105553)) (node (lf 3506479) (lf 1126007667170312260) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1188989886728962057) (lf 3178869) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686285) (lf 8855274911780210950174) (lf 11879686285) (lf 11879686285)) (node (lf 12322848423588720590862) (lf 882794047046451212) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175145169) (lf 693632415188598798) (lf 16175145169) (lf 16175145169))) (node (node (lf 26939175837705) (lf 7600770206279531741200) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974287311014) (lf 9371927866530652176424) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426780905495) (lf 1157552657918656538) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578660539) (lf 7748524306153106620438) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50029859659787) (lf 1116991673835913240) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819292335) (lf 1144030865665278036) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1157562557281550418) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 8560181053094384680996) (lf 3408145) (lf 3408145))) (node (node (lf 160531650773029) (lf 7527091322972686172188) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259987013) (lf 9298239987019668127816) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 7231763265011608305676) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 1126027458379612264) (lf 3506497) (lf 3506497)))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 1564847) (lf 9298140884738121613342) (lf 1564847) (lf 1564847)) (node (lf 16174948559) (lf 738678859104550926) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 9224119712466432475150) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161207443) (lf 963869285968166928) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 9371846803936382615596) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 90170758889508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 7305649328194964455450) (lf 2089087) (lf 2089087))) (node (node (lf 837756402579759250) (lf 9298077831044803428376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548465) (lf 9371864823832450269238) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 6051171642093026263048) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 8560172046994641551398) (lf 3522841) (lf 3522841))) (node (node (lf 161631296618535) (lf 8043744272225569259548) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147913) (lf 9298140915524447191126) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598065704) (lf 8559982881516640485388) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 954862088324022312) (lf 16174686383) (lf 16174686383)) (node (lf 133605361361107) (lf 725164212468531222) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372063017957968232630) (lf 1107963581578444814) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100615582834835) (lf 6862891440528599253016) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325083) (lf 8043618181331607306286) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 1107976778603741222) (lf 14564384921) (lf 14564384921)) (node (lf 2105599) (lf 882790196608270362) (lf 2105599) (lf 2105599))) (node (node (lf 17044242358287) (lf 6715326497336932417564) (lf 17044242358287) (lf 17044242358287)) (node (lf 178125984563269) (lf 9372062982216054931510) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 693629116653715464) (lf 778329) (lf 778329)) (node (lf 3195173) (lf 1107976775717978150) (lf 3195173) (lf 3195173))) (node (node (lf 57727112241161) (lf 8043555122140730982430) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279243) (lf 17247862817) (lf 7181279243) (lf 7181279243)) (node (lf 893035) (lf 7305793435686459179020) (lf 893035) (lf 893035)) (lf 3424599)))) (node (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 12550791341) (lf 7896026205547059920926) (lf 12550791341) (lf 12550791341)) (node (lf 100344827939109294114897932) (lf 141296371859464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654084739278) (lf 6124994650483552600078) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 9961593105864873598986) (lf 9371630615761105649680) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3691307031) (lf 9298059825442386935848) (lf 3691307031) (lf 3691307031)) (node (lf 118761551708356) (lf 1157562553255018518) (lf 118761551708356) (lf 118761551708356)) (node (lf 68727732002907) (lf 7305658333195195957270) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 972865490711134344) (lf 8855193843688383250456) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980091037) (lf 954865387664212026) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 141300532609094) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7748380198661611896868) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843072142) (lf 819754098697355292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167279687) (lf 9298276008120105762874) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892581) (lf 8560181037701221892104) (lf 1892581) (lf 1892581)) (node (lf 3277107) (lf 9076743949046417866822) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261177481) (lf 3211639) (lf 110512261177481) (lf 110512261177481)) (node (lf 846773498580074636) (lf 8043681222930297585694) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893165199) (lf 1157540562351046668) (lf 13893165199) (lf 13893165199)) (node (lf 16846348531) (lf 7305649321597894688782) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072140) (lf 9371657637358869921808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974220062870) (lf 9372062974519473537064) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415315) (lf 1107974029354909722) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052860663316666) (lf 9224263832052555104278) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10404368998033204142090) (lf 7600878297068635340824) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325151) (lf 1144046258828066928) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 1157562558757945448) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 8560235096289913225252) (lf 3522833) (lf 3522833))) (node (node (lf 95119098552453) (lf 7379535384781250838556) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 7896161338824648720460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892551) (lf 9076437672385918910476) (lf 1892551) (lf 1892551)) (lf 3195205))) (node (node (node (lf 24740957921293) (lf 3342715) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226767) (lf 9372080983420424912926) (lf 12819226767) (lf 12819226767)) (node (lf 14027432081) (lf 1157532865903755278) (lf 14027432081) (lf 14027432081)) (node (lf 1684412239320891446) (lf 882783599538503694) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 18522275864) (lf 9150404794865009737744) (lf 18522275864) (lf 18522275864)) (node (lf 16711622809) (lf 9298077842039919706156) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061472918) (lf 1125990077601628196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893577273406) (lf 9076536759274302636058) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 981886983952621714) (lf 9150548914451132366872) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515681) (lf 8855392018564662329398) (lf 1515681) (lf 1515681)) (node (lf 8523604047) (lf 8559928836122088685576) (lf 8523604047) (lf 8523604047)) (node (lf 3293467) (lf 7748524314949199642662) (lf 3293467) (lf 3293467))) (node (node (lf 127005875314855) (lf 9371927859933582409756) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906121) (lf 9298276023513268551766) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 7231862344203410636812) (lf 128108474212521) (lf 128108474212521)) (lf 3293515))) (node (node (node (lf 918828892453732493) (lf 116561320247380) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879653521) (lf 7600878305864728363048) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056162730178) (lf 1157516373765963798) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 6125012669280108625942) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532435) (lf 6198817661073102192664) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126004373065261210) (lf 9150485876150976970798) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 891820489163980868) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 8560181047596826542106) (lf 3162371) (lf 3162371))) (node (node (lf 52231030431771) (lf 7600770212876601507868) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840344261) (lf 9150485882748046737466) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827037) (lf 7305649318299359805448) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))) (node (node (lf 101716168335525) (lf 8043564129339985739806) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181393931) (lf 1157502079175065608) (lf 7181393931) (lf 7181393931)) (node (lf 68726792478765) (lf 9076680866765797359628) (lf 68726792478765) (lf 68726792478765)) (lf 3408225)))) (node (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 1523884) (lf 9297978755151535980574) (lf 1523884) (lf 1523884)) (node (lf 114362968211596) (lf 1157562552315494408) (lf 114362968211596) (lf 114362968211596)) (node (lf 139653413453998) (lf 8559964868217642598414) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 113811198828687) (lf 7379400270195359711248) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633159703) (lf 9298077839840896450600) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 1157516374034399258) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243630651) (lf 9076545764274534137878) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1269787) (lf 7379481339386699038744) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 1080976072835465292) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1157562556476244038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 9224119724561060380708) (lf 3326217) (lf 3326217))) (node (node (lf 270361) (lf 927840489754443804) (lf 270361) (lf 270361)) (node (lf 8486466157489772093634) (lf 8855365006862502707272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 9076842994153359736840) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 1126008766681940038) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294115631236) (lf 3342711) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879702695) (lf 8043708244528061857822) (lf 11879702695) (lf 11879702695)) (node (lf 5436465169) (lf 1157552656979132428) (lf 5436465169) (lf 5436465169)) (node (lf 8389599317) (lf 9076536752677232869390) (lf 8389599317) (lf 8389599317))) (node (node (lf 97316511015053) (lf 8855193839290336739344) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825541145) (lf 1135006073687605292) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 1157562553523453978) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615725) (lf 9224317875248083648534) (lf 8389615725) (lf 8389615725))) (node (node (lf 102815008792731) (lf 7527109335172172431384) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056831) (lf 8043618185729653817398) (lf 1056831) (lf 1056831)) (node (lf 14832804045) (lf 141304022384748) (lf 14832804045) (lf 14832804045)) (node (lf 3326229) (lf 1044925280752042020) (lf 3326229) (lf 3326229))) (node (node (lf 99517413499013) (lf 8855274910680699322396) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 9298140910026889052236) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 7231799293808627335180) (lf 15503777959) (lf 15503777959)) (lf 3342661))) (node (node (node (lf 9887797112474236461066) (lf 3441021) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288702993) (lf 8855211866882985787432) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1044923633766301710) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 891790798793261070) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650343447) (lf 8043699229632225706000) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624059232283) (lf 9298140892434703007788) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 891803996489564198) (lf 5973401625) (lf 5973401625)) (node (lf 17114783935) (lf 7748380193164053757978) (lf 17114783935) (lf 17114783935))) (node (node (lf 103914386186381) (lf 9371927857734559154200) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105505) (lf 8855401025763917086774) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 5682272789415183171592) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 9224263840848648126502) (lf 3440925) (lf 3440925))) (node (node (lf 126455515512999) (lf 6715371534432717832222) (lf 126455515512999) (lf 126455515512999)) (node (lf 8560262138234951729288) (lf 9372063002007264231514) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 9076536751577721241612) (lf 136904835670185) (lf 136904835670185)) (lf 3359055))) (node (node (node (lf 17043571204107) (lf 963877534855512118) (lf 17043571204107) (lf 17043571204107)) (node (lf 2506806) (lf 9371765736944066543656) (lf 2506806) (lf 2506806)) (node (lf 8929206034056095482002) (lf 1157533965952270358) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8120901689) (lf 8559982887014198624278) (lf 8120901689) (lf 8120901689))) (node (node (lf 963857191877664914) (lf 7379409281792660979736) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 9371909855430677545006) (lf 4094009373) (lf 4094009373)) (node (lf 6241869907) (lf 1157552660737228868) (lf 6241869907) (lf 6241869907)) (node (lf 3227907) (lf 8560235090792355086362) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798358) (lf 8855148809891132719132) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125908377247941) (lf 9150512904345811009594) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 7231871349203642138632) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 8560235113882099269700) (lf 3326247) (lf 3326247))) (node (node (lf 101716168335497) (lf 900818892124389406) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486246157188956170) (lf 1157509775756574728) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 62129722466349) (lf 9076689873965052117004) (lf 62129722466349) (lf 62129722466349)) (lf 3514795)))) (node (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 7600896314765679738910) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1157509776025010188) (lf 1695823) (lf 1695823)) (node (lf 62129722499121) (lf 6051225688587089690638) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 927837191354318991) (lf 810734804009205776) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322663) (lf 8855401018067335692328) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 1157533966220705818) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306040904549089338) (lf 8560172038198548529174) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 32437539397643) (lf 927840489486008344) (lf 32437539397643) (lf 32437539397643)) (node (lf 8523341855) (lf 954876382780489806) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 141301337915474) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 882795694166409252) (lf 3211535) (lf 3211535))) (node (node (lf 1319065) (lf 1116991674104348700) (lf 1319065) (lf 1319065)) (node (lf 1035945575865442498) (lf 9150548940839411433544) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241445) (lf 9224479997138087886856) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 9224416987425234813010) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (node (lf 12819226791) (lf 9150548917749667250206) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 1125988426924900364) (lf 5436416017) (lf 5436416017)) (node (lf 24965513300) (lf 7748380186566983991310) (lf 24965513300) (lf 24965513300))) (node (node (lf 7674638256168252850316) (lf 819754097892048912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9371765739143089799212) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 945846092506480676) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389500989) (lf 1125982378402873366) (lf 8389500989) (lf 8389500989))) (node (node (lf 102815008776339) (lf 8043681219631762702360) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 9371846809433940754486) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 7231754255613330292744) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 1125990074984267812) (lf 3326231) (lf 3326231))) (node (node (lf 1026919682631049348) (lf 9371846795140289593372) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035271) (lf 9150666037728258162766) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 6125012663782550487052) (lf 62129453998121) (lf 62129453998121)) (lf 3293511))) (node (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 9371729708147047514152) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 1107974028549603342) (lf 185823505580115) (lf 185823505580115)) (node (lf 135805995245751) (lf 9076743918260092289038) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1252030385236410391) (lf 9371900831738748370960) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 11585104751533025091610) (lf 1135006073821823022) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 1044926383820439590) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 9224119719063502241818) (lf 1056895) (lf 1056895))) (node (node (lf 990895282853224602) (lf 6198817663272125448220) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1728707) (lf 9150666024534118629430) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 6125012661583527231496) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 9224317884044176670758) (lf 3473695) (lf 3473695))) (node (node (lf 26940786663461) (lf 8043537107742221467678) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181295693) (lf 88520216551438) (lf 7181295693) (lf 7181295693)) (node (lf 9150634525732254580904) (lf 8560036924712169029644) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277139))) (node (node (node (lf 43433863553039) (lf 954876383787122766) (lf 43433863553039) (lf 43433863553039)) (node (lf 103366442524836) (lf 8855274917277769089064) (lf 103366442524836) (lf 103366442524836)) (node (lf 5704933445) (lf 1157552657650221078) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315186392) (lf 7231862349700968775702) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1253401) (lf 9150296712871999160344) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 927841590876684342) (lf 12685107373) (lf 12685107373)) (node (lf 8255135827) (lf 1157560357318737988) (lf 8255135827) (lf 8255135827)) (node (lf 3293443) (lf 1044919783193903130) (lf 3293443) (lf 3293443))) (node (node (lf 105014032031887) (lf 810740302372732956) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412634141899923931268) (lf 9298122885732774887482) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810593) (lf 747672312182259720) (lf 1810593) (lf 1810593)) (node (lf 3391789) (lf 1044942872938086468) (lf 3391789) (lf 3391789))) (node (node (lf 128104447385737) (lf 963869286907691038) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315529805) (lf 882794046778015752) (lf 7315529805) (lf 7315529805)) (node (lf 13429734148749316948012) (lf 9076743917160580661260) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p33778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160c2be8492a17f11040594b5389262d4a42ac83910a7215442950bd822a24d285dc58706ae0d5403080c2a1731edc85bc76d035542d63b587b58fd61ed2856d0ad161942ce1b690b18dd21b9c5b486eb16ce42be31b8b528e8f1c3c3a350ad835a09f25a6cb4d0aa22862855d03d107142a61b387ad8b1a1eb4853c8450ff542962be83570696058a851c34b068611a41774b0b8c662c2a850c04507e91f7e23086fb80021f7c40c86faa13f16b4307509d8dda1ba4373860f0b2a1ab284dc5af073d42660be8148a12f161c2c1801100120f6a84ac76f0e2321143885093a00e072a585c6e90dce1aac28884688eef1ddc585838ea1230a3c7f9508f897e0e7a846c0c9000d422e37686e70c1e18542d782491a1e109462e50898dce15842c5508784d206b4101439f86ba0e7a842c3430aea0632841c13b000d42060ce815ea0ff0a3c769507b8ada41ec366507d8ada40fc83dd05d0fd904f60ce813d02bd41e61af84c8a0ef0674180832106b141be83785148c5b1bb4228862ca0eb309c6148358a0e71bb431650718a5e14c41c147a18f420ce2833c44520ce162a837c47108e618cc28c506d84060834835c5ab03b541a61ad8380a0bf417c19c5067877210ca335c35d000d199e33385950cd5419631786629ffb1c3c3fc47399ffa1ce241dc7091075418e2b6875510aa1fba830c7a110b321543bf47f58e1a1fd42b648218ae210ca3eac7f70fa91e0e3c1882110b1417e3cf905d90c2217a82dc8470e7141662808f348e9720c43a550578b3a0e0282ac4570195411e8238738a0a7175c3424c21984630841ac505186da1222667cccf19a20d62827c62f0b3541360d6904b860a09fa824c5a1082904360cf810c830f066c0c348ef8336067c4775027a04e1ce2089c19f0225411e42387c88ee3409c3b85045a0461f72821c5ad0b35410636985ad0cd91e5e4308796872f0d741cb503f8dbe1b4281ec8550ea940ee37286230672207c41087a497b31f74424c83110912e4e11580688fcb21843f247d790c21f5a380c7e10c7e1c04415480f908a203a540d007038d1ff63fe858c94ff12f4334473b8ee61a6e40c873a8d2f0d541a58013002208ba34ac58706ae0d5403080be8d231ba437386950d221a5c34d8bd894f31bb43758a8114f216ec53f46958dd21b9c34a8b890d1e2e4a34ac6950d122e1a3dfc7eb0f7d40e67f1876ea06f107c7eb503382ca04ca818c6ed0dd640ca382c7050eed40963bb839116171c143e0446983821ba4373857d0aea11a431785ad0d562c2c28a47bb8f760e42234c6ed0dd21b9c234858f0b221844356823105a62fdc812474982ce04cc04787490e3f211c38f50258dce1bb4234858f0c2209246598c6100861ba437385910d5a401616986fd8dfa40127f8c5870aea031c2198c69897e03f2234c6ed0dd21b9c234860f0c2a16542d782310d561ab427a82d3049231a47f982911966318469980431935327e0ee81e703ca304c666800b0375326e212902498d3344c68782910bce3f72234c6ed0dd21b9c20f84690d5e1aac16985950c661844118824917ee348c6598c611a66010c280902497ef0a447f88fe88f97071c3df87eb0ee91e3e7f4878d8f1e1bf637e86f98df60002234c4f5083e07041a18351054e1ba4373857d0aea14541af86330d5a0b4c2cd85af0b4a11a46898c9f008e3fa43c686f90f960fe42f38d0e88d315f42ba851506be11a46598ca705221bd41c8838d094e0e9c1d68c69193640c45fb4b07801a001a37acb070f7511a627a90371a5a011c234838d0f761bd43e483f90bce34ca234c35f07420e9c1d68cff182600342348380a06f3fa4148878b0f1a1bd437c87710f761d2c0e48391071a1254253903518fe011c063813302ca03f281ac6ed0dd616fc2e08b5ea06716fc2e08bcaa0630034817c0c7000d40b624f902b87221184814c7bb204f211c3ed50258bce3f5a811c8310f9540861b586f18f5a1bc4377c6ef0001407e3d688450f111db6382876ca03b3f343ec501b86a20d2c1404fc580023f140d54731908a1cc280cc03f02a604c280bc291202b127c80150138c6e404613c900108bd403e3f587e0900320042c6500d8b1a117c400c801201720643ef500987761762803c58d0ee2211c3fe50058f1e09e2801c46104f640063f087eb0f213ffe23e8cfe9ffb211c3c54ffb85223f762c68fdd04f53fe6008800696171bac37383510686198c33284c1054911a62348006934f054c4d34b078dea1e2c13d4afd8dda1ba457e8b070be62c2a7fbc5830afa004c2494ff582a6034a7f9c2751fe3072c7f7cfb10f153fb63c586f50ee207227f5c28f19153fa6148827a9fcf20042c64fe58f123f8e42287648e33211438c4fe18bce3f527dacfb50f953f7e2c682791fbb20047edc8190f1d1bde41886f69fb302d404e4afb8c922bea5e0c64717813f5e7dc83f88f9f1fac3e74fd587ee1f2c37c8fd38dee00027dccfb90f953f467dd87c89f9f1f1c7e6c8450f593f2e37586e7097a198a7e4c1cb1f7f3efc3b84fc78b1a200c37fc7010dfe00027e2c765108a1bba7e1c3911f831eec7dfc6f50de71bcc0004fbd8ffa3eee42387ba9f731be43ffc7ff0b193ede2fb85f917a53ed641887fe9f6700d405a84189f63211c3b84faf8dda1b9c12186109f5b10f412e85bf0c45) (ReplayFast.packedGroup 6 0x2dec3458b7896e71ba44d68b730d162dc2872d0b10a0a438a858d0b11955438e62084091a6d2ed62f28a80917b2bec455808711792bee03e807f13dd1c865db8bb50bea2b2237bc167011e000437b872095cb0c2c0b143d795ca2bec57a43d587aa16041eb50e1889614c42c546238dca188a86fc453017d058e0ce8162a1bb0bec36050db8c5e430a58ec00d0b3a2c7286cc56f0ae6106286bc4e30ab611142c5440f86c610e4207472b8ada1cac0bd50d589ce0442869c62f0d591dde3bb81c8a1a310641be50cf848208627f5c6ed0dd616a41dd8fea8f8b16cc3e250cd98b219c46304fcb857207b23e2c6311f951cbe26f844104be06642dd801b01660ed439787ab0f892cce37486e706a20d2c1408b328e5b1fdc39650c984be110405750c78012001a861c5a70b3517262e4859a97130d7400683bd06fd1d6e3fb875a94930ef401c4a2d86960d0c17749bd945a273c4de812912f928b65248a2d023a2e2285fc5f31a6d1d8e1b6841c8e1f1c3c3b150bd9956054c61d4b91877a00da542cb2f0dd61b9c5c885bd15092926091811b149142ee67082911a5942c62048c1ea15f118c24543818b420e02856c58306ae0d440748110a0c7329c3388cb28f470ce408387a30e8720f43a150618b0e0d5c1aa8095018140063d1833882bf15f41ab834b026a057a597c35106960a0437686e7165d3fae2ce85d89f7b418419c4fb58dda1b9c2d786109a1f10bc30a48438dce183a3cac743107a1ca214cc84305321c3c3ca4be78b060d5c1a8800902292ea61ab83510b0604425b4d06302a92aae42087458fee1d12548c6ed0dce2a442dd8aaa95231bb43738a91175129de2de8a768e571d743f6470b8e161caa3aec8610eb92d9e3c5882f908e20ba5b1d00104ed2d4e37586e7098a198a5a6cd0f1a3e127c699481f9a660d441a1881e955717045554b47880633fa548c5bd15212cfe7f58ce8963b0f341bf4b0da16a06a255fc70f0e5d29de00c8c0a87130e2450ccfbd0b1926b6373835106960a0458e49358dd21b9c1488d390d5a2346176846890f7167c37686eb0b5607cc2ed481f99ca0a9c148802e903b1eb41b547d38ff616323bfc0410efb16347da83f48eab42d40d347098e16207a383c35106960a1a2f1c009045d01ce0a8821b0bea013c0398c3a8bc3178c2c785e08c4b003c0034529802610ee006820c84470d541a88205041602460058006805f1bb437586e90dce1b742c1857d16d22d8c5b3802f167e10f426d85bb216210ec55f82590bea189440e87090f86024429483b48123088c02486e7012224d40178b3f0b0e0d5c1aa80170036030c46842238dce1bb45b1802f167e10f43758b670b761ba45b4843b157e17d436e82590c4a206c383877f161a0be41a8834b04461c9e0d1828688771b9c3768b630dd62d9c0178b3f0b761ba45b4835106962c3421d8b470be634ac14386ed0dd606e40d685e28a530d84249443b8dce1bac5b38091126a0aec0cb802f167e136c3768b63087a10ec294804900ce01844d688d104be42fc39387290e561c1c384870b0eaa1d0c3d287f31432041a294c43b0dce1bac5b38b0d012224d415d86ed16c600bc59f85bb09b610f42c3857d06aa0d2c20e822f06c2068c0d683b514ee1f1412e81ed0e1e1df221dc6e7012224d40178b3f002e006c85d88d081231b9c04890b110f6160c2be835706a2124c24681110d2e40ba048d0b10dce1bb45b186eb16ce00bc59f85bb0dd22da42c1857d06ae0d441a58abf0bea34ac5868493050e04542ce800d03fe06ea017c6e70dd62d9c3748b69215e161c01780170b0602441ec85b921860d8437386ed16c62d4c5a3843b0dd22da42f985290dba0d441a590c70092103c3e987071036189412c825d157e42b453b4091a1860dcc1b086e70dda2d8c3748b6916a62d1c2f98be7087614a401780170dd62d9c36e835506a20eec69585bd14ee083410585b703b6431c024840f217a1f4c38387ef0ada0244115806c81231b9c2c3835706aa030404a80911699431e3738b53168e00bc00b858706ae0d5406190c911a1430e01780170b06161c1e986e70dda2d8c3748b6916a62d1c2f9857d06ae0d4408a848b126a040464180c7097e03e2859c0c5000d2d4e37385830afa42cc8618b52a17b00bc00b86e70dd62d9c2c1835706a2137c85e50c38dd21b9c5b486eb0c6e2d9a860c20b181f16dc386c24303b500be37386eb16ce1bb45b186e916d20d541a890c10b7216f453b802f181e08342fa8abf035a2c32017c6e70dda2d8c3758b67218216f453b86e916d21b748638031005e24d446881970882430c5a385f321920124059872d0e1a208c31050c98dce1bb45b186e916d217cc61d80512199430e37386ed16c61bac5b390c10b7a29dc01788d1006224d486490c70b0e15f486190b30839433685289aca1871b9c3768b6308821bac5b384df032e1ba45b4804901661c9c394872b0e0e1c2438587550efe1d0c3d287f3020e28644d68067157e17d417c82209433035437486e716d21b742ba8357068614b417d856d02aa0ce40ba811703162862860d0b12186430285fc04900c223440cc90bea1973f343dc50c985720aec53b80311269431e12e825f14ee00bc46850c58b060d5c1a88114a1871b9c3768b630dd22da41b68b470be6303c1e68d2aa183)) (q (ReplayFast.packedGroup 6 0x16c401487610c1616942d7823319b2338414580290b5a08cc67485a519c216bc66c85950dd21b9c12e86ad0d560bb427a8c970086326c672423380521d842d785ad0b4a182c11882d51a5a344c119828b884a0a2a119c253161643a412980c7019229d411942d580520d0c3b085af0b5a169430582310dd60d4415382d51a162f2485d84250f962dfa16ac3430b5a0d44153825316160b5412ec5af0b4a165c2c3858307a20f64006825d000d1a5650a807d119d09762c1802900ea0d0c3b085af0b4a161c1e883d9001a16b41a882a70c16094c37686eb0dd20d5c2ba834b018e03242678a7502220bbc12e802f0066085c321869516962d7c5b2908b0be62d123f0c6710c9d0a2e376828b0fc217042de8b968fc31bb43758bbf0b7e2e623e5c64316951d862d7802900ea1bb437385870aea2bd2368c78b1fd11a4640c883287af2064425431986ae15d41a1818d018a063a129c5af04a50b561488a7284a716c42d6825285171bb43758a8684bb1bb43758a9a84a716941a18351054e165437486e70dba2db412983d715e61f2c3b082190d5a182c3fb8691018a43a41118af914e62bbc324854d06322fa468986d10516217c430879f0fc20e1c46682d50d1a0ce412e8a8e919b1bac54f8a788fc32bbc37586e9153a1a3453d85bd16ed1a4637385950dd21ab43fb80290f962bcc1a18351054e15f42ba851716721a443f081dd15011fde68b8aa11a711f865cd8aa70c92344c65982dd084a2de23b0c3d70f9623443b047cb952233a23b0c5a507ae2bcc12980d516da0d0c1a882a70b1e1b741a582ef022e0314874822315f229cc324854d06322fa46748d390da221943fb876102ee1f2c1078c9f176a2d323e5c6eb15da296452e814313a50f5e1298b6d0b4a0d0c1a882a70b0615d4263857d07ae182c3e5909d0fc233846768b6f0a2e0314874822315151f862c18575098e0d0c1a882a716da0f5c30585a504a61f2c84e86e90fc20314874822315f22a2c5518d2f21762a623f0c34306a20a9c01480750b2a0d5c2be85750a2e42145b7893511991f2e2ca86e90dce1f2c35582ed09ea428c66e84610fc21fac571c79118ed1f2e169834b06860bbc06290e91546088e2cb822287af169437686e707ae18546898ce91a5a107c3e5425396da0d0c1a882a70b0615d4263802900ea0d5c53a818f04a62336017802900ea1bb43748ae316ae2d6c507860b169201f44668ff3042e427459a86950d1a42fc5a14ff395c61ba45ad86ed16ae0b4c1078abb0bea3fcc6724b6d805201d437686e70b0e15d41188af588661852579cd0b1a5a127c68d4aa386860d4415385830aea131c3748af9151634bc85d8b6d0d162d6a3e5c6ed0dd62bcc57a83910b7a1f2a546caa30b762a32548ccd9093e3372545c6eb15222a2a550c49f1a4d2a463758a9120622a82803c3570b060d44088803a805316c40144b9f80b608ba545ca91173e16f45454d0783561d962c690a70ec900a62d7802898ef0b4c13c4bd789fe14146514aa78dd61b9c5978bd70b7a2a9a5cec57d0aea14645aec0c90a252ce659c8b7b0dd200bc59c868d16b92e6e5bd8b39052214146594b818dda1ba45978bd30d1a2e0a014c5950dd21b9c01486ad05da11a462585ad0dce165437486ad05da11a464b8b810b4a33a41a18351054e33642cb86ed0dce338411190e90492185457c8a73083e19245ce4b818dce165437486ad05da11a435585a519d20d0c1a882a719b21bac2be857519c21454063846b14ea31bc253867116b12a7654e85bf173529663758a5914ba2bb25bfd02503952dbe37486e716de2dec5c0868b16fd2f1e4228765034d2e760238fc296df1ba43738bc716f900a62d68028967f2f9c8524aed8dda1bac5764a9f8b7a2dba3ddc28f191d08ce69c8ce919660b747f9402986860d441538c770dda1b9c2c185750696169412486150432107c16982ef022e00a40628145027e03242678a75005e08cc129c253173a344a129cb3f153d08ce5718b57141e2d5418e8253032615240bc82330ec21fdc3c3402986860d441538597044643a40148a7514e633846968c7f1fd21e2c4238d0b094e1eea63bc5ad18ca312c63082910dda1b9c2c38575086618542f4823121252eb61188ff2974f1bb43758bcb0c8a2d5a5cecd07094631da59fc49f094e31ea548c6ed152129d653a8c6f05262cfa5b6cd0b1a5a42ec80a8d1a95f3297c5e44aef94be1bb43758aaf0d1a29e45c585c116d92abe37686eb0dd22e9a54fcd230942322a548ca9f20622e7252fc6eb0dce2cbc5488aaf0b7e2eb252ec5bd0b7e2bba52cc6e90dce297c52e868b14b12bb657c8a5b0b822bb2014c17d0052026259ec0c502fa03f259dc0c502fa053a400c80108c129ce37686eb14e640d459d85bd167929d61488b3e94e71bb43758a7314ea16ec5364af7a00e0722014c597000e0d5c2c1835101ea00a408a4a9b96ae29c42de8b5895331a345ad4a8795322a6c2dd8a86955f1bac3738a91155d0f5e37586e707ae2bdc322864315c52bde37386eb07ae00bc3238af6a1d705f40504bc986a20d0c15390bb005d2a862dd8aa0978f2f1c3468bc8900b20142c64ba797b62aa42e08ba6a1d3165c2c3858307a22c1c1ec50e799ca0a446994b398dd200bc59b868b16712dee34c869316652de637486e716ea) (ReplayFast.packedGroup 6 0x44de1d08495073944d624a83908ca3125432851338b1e0e6a898c5a90735074e83681d2a1e30f34878512f897e423c1ce8445225d1b5615f86d5055144be1ce91090786443a896cfd3220a408c5b7512ba03e09e2894c63308ea11cc256910ea24f10a487b51258d661aac181c3030d890c2618486c4a247181c2f0512185861a0288fc429077e0e6a5a9c75506cd0abe2128b5285570abc19e82aa96a72d4c1c6511d8462072a88dc129011d44661fb84f508ea11e41b5511783ce072288ac59d07760dfa5b7c3a116dd444e27a8495221144468858474a21f141c286858aa21b203c3e9510b80060e0a884c63308ed02de05b8068a20f3f341b351058de20d9a881c4250f7e0e42880c149033a05642c550ff89021172685c5011a1543f682283f8a1f70e0c23c845e97370e7c1ce841f07422e6a87cc00d077a41a287bc3b7073543d62d483bb073543ce0f181a6a1e3003454e50ef8b5243ba5b6c297039520663488818906b2db441a50ef87760e72876ca19071d43a61fd84790705437e201877ca1bb1eb441e50d58b3a004454e837f09c214dc2c550d389ca1a02868c2d3028d43261ad859d0b3542fe1d0847920d1429e32785c1039142761d3838ea1170eb41c75087852609da842c6710c7941c65b6858ca0af10941fa8fd10721414e1bf8383074211e41c79029a0521172826c101206b038c34d86f8a0631bfc80ac79104ed0bae15f82a885cb0b941754b578b422d5a7fec44f01810bae17583589fe709dc31e8fe58fe61e22209c41307053f3e2128fc29f6b0e841c74271888e09c25b7cb6f073509c613890729f5f100c23f836a9f5b07a40d34d2d87f2345e24a841f073d344e280839b073a107c24a8d0b87f241144184cd9a01e1daa64fc24d03ad326e2408bc996c611725e3c1dd00712f061d0841f07352cd623f8b34977f029438dcfd30e3601625dac277174f3f940d54b9b87ea2e667e78366972f1ff4417864e972711f422e4b918fea21925bfc5a100260e0a5bcc671090218f25bbc40306d521161ae884496df107c1fa4b6da01e11725abc013037d2d4e1fa83a107f60dfa5a6c6f31f760e3a5a4d04507ed2cd622e901d06d51ce613b873901c52c761ae90b296170ef401a4a4988120fd2423c7930fa1211600790b2907b100c1b348318a021182414c4250721209e31087090fdd206632884610d8e13d43594073814601ca409c35b21a120265d38b2e8fd700345244525801a2e42207c525081d1eae37090dc8f3b1bac82946798dc619e20aac19502a91b3636f86cc8d9f1b7c36746cb8dbe1b2a055c199015502b60cc80ac8167066405940af833202ba083c197020d1b0637086c08c431b94310479b8f561e6a000c79d00011e4e3ce87928ea31e743a8473f8f3a1cfa39bc79d0e6d1c5e3ce87168e9f1fac3a7473d8fd61cf239ac7eb0e691c763f5871c8e2b1fac38a47e7907a1f9a3e1c83d0f85201e40c88288e9b20643a6473390321cca401c83110251c6e418871a8ff3211c4044713908e1c4a3f9c845104d1fc642288068b1b200c2c6456d8ff215b23f7c7f30ad91fb63f8856c8f4f1fbc2b647a58fda15b219cc7a706711c0e3d2833880031c0c00048438dda00a44214af986b63fe20bbc19302ed05e60c9817881630664058417b832605ea572c06315c92bd60d090de95e7067c86a438180260e02577c19921912bb60148b5295470d6c8384aa1858a421a54fc00f17252a761ad905695370b1482640c38342030a060c1a101810dfe1ad837e817f068405f415d833a05720b0c19d02c1063e0cd818e8317066c0c5437d86b60df21c1c35b070511ce1af847288e30d7c238446f86be11ba54cc6e51f590dee1ad837a873b0d741ce439986ba0e621cdc35d073511d61af847488ef0d7c23b4115833e0452087c19f021d04460cf81108d8b1ba436246858dd61a12341c6eb0d051a0637586808cff1bac33f4189833606220c6c19b03191b6e37386da8d871ba43614a9186b62c72547cfb50e452a2e2d88fae8ef320f43bc4a878d6a1ac23d4c3390ada3ff43d44a7b8a7e10523fdc58d178e1fea3cfc79f067129e619c87ab0f5129762d7842f073d296605a806c941b100c7f049d3808a326a49ac231043124be7dd876686af0d5c2c18351022a03ea470c22f04292346144827a919b0b4c430c21b042d217e12080a0909701147eb48338482076a3fbc2ed04311f2e7d881ca8f771adc2fd476188d21c9617686e90dce434a391c0290dda1b9c2c385750c1e1bde30882490865182e7dd878a85ab3f041c6425d8f3a1c92129c7eb0e4508ce2538390805316bc2d8802884471eec67640298466094c2cb835506a21694102820b001642342d28233044615d42d6858304a6031c2678a750b4a182c37b825d0dda1b9c30a834306a20a9c1aa8233040a00a42be87611616428c28c821716720b5469c4761884a336216ac02f005201d42ca86e90dce0d5c2c3857d0aea0d54107822b0d5a02fc28c82d5167234ba37bc233005201d418c822284bb0d541198351040a082c0058597000e0d0c1a882a704a60d5c2c18575018e29d42678111141a24bc5a480d904ba322a305c02900ea161c2ba843285ab1bac16a86710d290b563228649147e01f4470428b80861bda12ec6eb0dce09745e0802e84bb190c3248b4a8467))) (q (q (ReplayFast.packedGroup 6 0x11a43b082ed21ce0a9c10b8a7315362c22075c0ed0e460d742fd85e715161c8c1ae817709ea16ec597898501da179c0758a8b0e460d740bb85b90b820e841aa835119da20142c687050f9e09642fe820b083e002c1d883f5008e072465b90b304450ec61fd8b8913a109665f5835d0b762cbc2a383a100521b74556852104b2305c00591a684b3201438284db0b820ec43fa8a810392219418e8b8081d72a2c391835d0b762cbc0bb854709ea16e42e084db01da0e8401486ed0dba161c1aa8351040a2ab42908b8d00ea0e741cd80eb0bf6179c2078259218a243c0cb8985182e0ec400d856d116e1c3c061809501262be452d89e108ca0c740bc85011a4d261601486e90dce166c357862f05a60bb45b0846919d117ee0148d370bf6166a075c72300520e841ce8a8b0b720d541a8820502ee13d42e085bb0dda2e2c01d80370a4a2cfc0018be7200e103c4c280eb029242f25c5c723074200a45c6839b06aa0d2c04a8b8a971b05dc54585b906aa0d441028aad0a421c8c1ae85bb165e151c07683a100522f6c1ce859b171a103c00687eb215a001a207ca8b0b720d541a882050b8216ec37685870afa10542078a9297b716ec59784db0b821bb436e858706aa030445b8199087e1fd44328bd18ce21b2a5e6c31f0d9d2e362fd8d36971702d44704b818c8a1b325b4c62f09952d863228fdc95b3002c0f88038955f002c8d0417781da00a40bb8d370bf61c8c52bc35d0b3517ee31786711a6505de2dd83a10b72179c0bb8aaf0fa6203c2fd83fb2352103a2fec029073505de2f385c10b760e842dc85fd07f617e40bb840f81da2744391835d081d27462018d02881f00a42cd862f081d1f565458cec8bfb0e84014858d0f9e0fc420f85fc8d9300a40a1c6330b3503b60a186b701d917f61cd872284b3161c2be906906f6004420c41778dda0dfc34b91a914ad03b60a185e504b22cbc34383a10b721bb437586e90dba15f42ba8aaf17b6136c3ea851317a62dec2a38bd70fa62e3408b880f0bf617f41fd84390a3e46a407686410d92274409b817714951b260ca82f700a62da20bbc6dd03260c7c83e40ed8dda1ba42be86870aea144c5e9851f17ae045c59785470dd62f6c36e8583168e1b24322864316c22f3426580d501da03cc4ad8a4b032e05dc387856c8fab1ba437586ed04b22f6c1d08aaf028617942dc91ad0fa6203c2fd83fb2352103e3388b46828709641d085e902862abc0ee840e828717a412c8b2f0d1a1a2c0a185c1081d16fe24a846082871c8c2f486870dda1bac2be857506a20d0c5e88b8b100a144c5ce851902861e4c3e28d3322b6320c54584bf054e03f212cc5bf04b210ec2f985e9151e2a2c12482311086107c5408c4b087b01143be443b8bd2103e5478a8b04622a0467242598b760e842dc86eb0dd2161c2be8aad15b209642fb8bbd082a10ec23c85e90fa61fcc31c42598b720e842dd8aad1702012456c82590dd61ba42f4843d0b0e15f47f38621100e208c2078bbd22ea1052207c7d5081e18e25c0c6eb0dd2161c2be841918762ef420291a919f52b6637586e90b720d541a58ad9185246ac5de8b81045e30ec8bd840519f546b63e28722a3571ba43758ad90b0e15f45c08418985317a42dc8c29221b44343004c2987f6100c2048c29235314a41bf4c298dd21bac56c8c2917030d541a8822b170145d621d84790c7114a61aa83510a5110ee1ad91750875469e579839ca34b07940e34aad87421bac3748aaf0b7e16ec55651a3822200d28d0c1f10375467e27f919d80823f528cdc483090233ca392c7230f8a15f42ba85130e4a1452666cbb5199946660f281a72072071a406c70510192a163c9827895072a0c5424aa78f9e0fe2542ca8516f62a9a8cbc1d914e94656001872306ba2e3e2be834b210642025c0ca8b04092a0e37686eb0dd22e045bd868b171a2e3c2de8a8297031ba45c08bd50b7a2a943468a7c97ab1bac3748bd50d1a2e128c9c3fb06f546467e68368a31f0a2413b464b8ce2192a8c6c79104f5462e02186fea31344dc1b44af386a2001c01c80e915e5461e3d6836895c313fc23048138cbe461a21dc5870afa0d541a883810876204a56fcced052234e256ecae115ba1a2c56f4bbf807a2efa8c3c35106860aa28c2c7fd0ff2171a8c1cfbf0391460638b87c0a2ff07c40eb50cba1960e32883c38d220e1ee2605c3a721512ff68bf8c0b03ca2ff28bfc1e303d23382837c5790ae213b4273906ea2fb14bc28c517b80260dfa8bcc32d031900c601882cb022945de27484e1072d45d60089068989f3134627858aa2e718cc28880c908e931fe050809b04ca030a305c60b04ed31f663f8c7d06b145c6251904ca233100c88c516f88f213d423a516d851207628b5c291039145a614b81c8a2cf12548b2c47908e5458e2d2859aa2c314440649108a2bf0d1c1a68280a2bb3f6c8adc29304f542361af908c825f1be43a6812ea2b30c141308358a2af16bc1cd43098d661ab42998308985f30bc61683589947328c6508358a2ab0a440e2515388fa18fa8a8c6710c7511362269072a29f10242018dd8a29b13b4088514b852209da348c6910ee545162d59144a293127c1c751478a6e10628a2c1f303ad417e82f86cea2870ebc41e5141858a082a89fcd17106144f624a839ea277120c5bb513988ba) (ReplayFast.packedGroup 6 0x1644374835506a20d2c1a186ad042e34dc6328ccf0436179c18c8d2f0b3a27445a790a0863300b469b85e70dda1b9c0148611151633b412e835506a20d2c1a18ccf04622cb2156c25d005a1bb437380290c222a2c11885870afa0d541a8834b06860de420a859d02c233b469b8d2f199e07942f38a8084bb01cc2c3857d04b900b603985870afa00b412ed049001e08ac1bc8216805b0974545872300e61b9c01486ed0c1e1644375835506a20d0c016800300122f9c10182ad15da0a9c07c83930bc2168a156c35515160d44039802d0012080c1b786e70052164437583430632468437380290dda183c391839315160d441a182ad0dda1bac2f0834b14ea09f45398afd1a550c66016800304ba0dbc3438a8b0b2200a437586e70b0615f42ba835106960d0c33182ad09260a1c239851314ea0c6457e8c2886330d2c1a88287160900b61b786871516164401486eb0dce0d441a1837911ae1d24331802d055a29d459c402d80521c8c1ce85910dce1bac33186ed0c2209242c98073000e0c64545857d06a20d2c1a180c521020a9c03580fb005a0d5a3a4c593000e1a1c46b836f06f20974545859106a20d0c8d38a5f054e2ce48738a75018e2f5c3a48b47154e19145ea4a5f8b222a2c2c98073000e469c37380290dda1c8c34388d706de0de412e85e90c2209242be834b0f8a2f5c3a4908100d6028c52f8a838b0e160c2be857518ba100c6274a5f8dda1b9c01486110462183c20f804507f21f24292c71f011909761b7807300220de4545835506a2167410285e90dda1b9c014861104921c8c118860f083e297c6708c59198a01144028a8104ba2ff404680a30a49297e34388d715050de603986ed0dce00a43088593041e2e3c038436f95160d541a885870afa10542ce820506de0de434380730e461bb437380290c22164c2c886e911ae001c1ce91a714be083c0308a830a4a329c6958cc517fa141435b8aa494bf164c039800700521c8c1ce86ed0dce18443078217232a2bcc830806893cb0d541a88009212e083452f49d193a234da4c3d0bd1771235e2c98b9d000d1dfe2fa8ab28e931ba44d68bb70d1a2dca392c48d06f901ce37385910dd201cc356816185da15f437386e90b221aac2ba851508d21ab416984f50dda00a430882310c1e107c1a88343151609243928c971896063415387491fe231ba039c0731572058461d8cab1a6e01042f485051fa9058655c857d0aea01cc28c85870832179c0b088d70efe1c8246bcab900e6235a3bfcab900e61b9c01486ed0c1e107c282877f183d05860b0859f0b422ae42be857500e614642c384190dda1b9c01486110362083c46b8a832351235e37380290dda183c20f8cb7008e1df20b0cab90afa15d40398519069605842c384190dda1b9c014861106aa0d441a1822f11ae1c845a88ccf196e310410f8249130e063408e89e496a30d2c1aa822f135a1ba4282868b19262b3c10f8c1e8e431bb4374872091af0d2c1aa822f157215f42ba80730a3205842c384190dda1b9c0148611187632ac69b85051592270c0278249017e235a55cc0730dce00a4376860f083e42c487190e5008e2ade2f48fd680e701cc55c90e3036a16742f48ab7199234ac37686e7005218441188a8b19ca2cb60f28a80956f1adc1a5835106aa08bc37686e9050e2adc2fb8b2c95730d2c1aa80730dce00a4376860f083e0d441a18ab91a6e333c62085e70082087c1fa8b4f94b61f1a55cc6ed0dce00a4307841f0bd22ae42c3857d083226a61a586e906a209fc58d48cb8dce00a4376860f083e1df2039c9a900e6161c2be84190b4206d45c086e700521bb4307841f169e34dc4658c40969f1b9c01486ed0c1e107c2f48ab98d6e1dfc61d49a98b4206d42cf86e700521bb4307841f1a5630dc465c5e70efd01ce5458072836b0d541a8834b068633ec2049075080633ea039c1b50b3e168437686e70052184430785930b0e160c1aa8351041601cc21790b3012a0f448d1407386aa0d440da81b10b42161c2be84190dda1b9c01485930b221bac3748583068602fc10b8007232a469c06480c509260a94331919b14ea2ae45a88b4f119601cc4d451a98dd234ac67b8ca70d6e100c2828bb699f733ec2028c3aa34f00a437586e70b0615d41a883430192031426591a1854a199252cc00914b145d67f181a8a18b1d940d450bd8dd61ba45de85f5159942b6280845e86df161c2be836f082941f602383f89f733ee41f84c238b26001a5f7cc2303d22fba803c83b0fd930a627a84ff0a0a347c65580c908ed2f6e23e8368971b3f6c13b4b8b8f6a0da25c0c6ed0dd61ba45dd8a970b7a2ef256fc3bd0fd642b41ce47558eaa0da209ec13d000d2ab611882149007200c2ff4aa7965e17cc5994a5b9fc606aa3a4c0430e9128265118a0901b623d24f0c5e70ef9261635f87a882bf057c57c43898c860e220bbc72301db03b40bb8d370bce0e8448789851516088a4c2c029073a13145458ade921f201445bc79304ed210e2c68761808a1bfa0bbc843085e107c2fd8177074200a437486e715160e7424a870f05da1abc27a85e71fce16348058aa7008a118462a470f805211a464b8cdd008e179c68945fd8456003c0dd45fb86ba1b2226dc02914ad05de5458176881f0a4c5cb425989ea1aba0bbc0eb07421bac1a8834319ca)) (q (ReplayFast.packedGroup 6 0xa437685870afa0d441a5805f02be1054008806901260e6c1b682810efe2c8a0afc0750dda160c2be8351069601c40378011001e024c2498287163e2c8c2a78435084d017e06a85750686062c0c7881f08761bb42c1857d06a20d2c02f815f02ea00440078493050e2c542f98b2282eb19ac391415f81aa15d41a1818b031e1ba437385830afa0d441a58003028204fc064806b0d5e0a0424680b51242040460b405f809201d437685830afa0d441a5806102be032402f8281091a2bbc591415f8b0e15f4033caf90829017e2c1857d06a20d2c0648281091a2312017c0d50aea0d0c5998ba9005e063c0c5806705f6017a033c5870afa207c425841900ea10541b0801100922cbc59985f508761c8c1ae86e90dce1b740af806711da001c409819709be050409f80c908821cbc57789cf0d5e149c55f8d2709f615b20afc6e702be262202fc5870afa207c4258419022e01d420a801100922ccc5978723005214b40aa87590e162bbc31b805f00c2024c89e88ba80bf1b9c2c1857d11be4234246402f8b0e15f440f884b083201245978b330bea1b9c36e85fb00be00bc48188ed122a064c17d852d02aa01843ac875b207a223c385825f08822bbc0b88173067219dc3d3402f80be17ec2c3857d103e212c20c8049082a2cbc59985f50dce1b740cb82bb09be00bc0ba817102e61af440982fb0a5a05543ad903d0672187c3d348139312018444d46bd808a207c55385e700fa1df2293c52d0a4e26fc1b689c482eb0d8402489e900c222bc3978a3106da18dc51d402f80be17ec2c3857d103e212c20c8049165e2ccc2fa86e7005e27a44be806105f614b4457815515de1c2c3ac402f89be0aec0cb85870afa207c425841900922cbc59980d50dba035c06c802f11760184409825f08822bbc38586bf0d7a1c0c0ba87ee90271b9c471881309b522ee2c3857d103e212c20a841900222cbc59985f50e460d74373858315a618dc568800708ca123202fc5870afa207c425841506c210640248b2f166617d4373806700be245445d872f158e0db431b8ad08bf715f41a58117210226b42fd86710e46161c2be881f109610547f5843b06ba00b401481431a5d17ee39187c5087600b42fd8d38935b045c599843b0dce15f42ba8515137a0b4c5418637135a011c2c3857d103e212c20a85e70e4600a43738d130a020db45e24a83808e207c55380d50bce1c8c01485830aea1904265839f083e0fd48ae87cc94bf128c68549ad9a46136c3178d2689b71c8c01684da903f00b421d8d370e46207c2fd8d1e903f2a2c40f89ad14bd207e54189ad06a20d2c13f8a8b1a661bac1a88343054e439c40f864316112a0e4d68d331506128c6418a8b0e4626b4699843b1a6e1bac2c3857d06a20d0c67282a721ce207c2348643108a031420c8b45036a004c3354a83935a2a2c52fd0e7193526b621d8d3711970d5c391484b954e26b23e5c6ed0dd21c845648ad70be62b52390c21b0dda1ba47db872088771c8c3e586eb0dda00a401685db06aa17641e3835108762a2c101443b88761f2c43d884b11961f2c01686ed00521bac2ec83a10bd24372465c6eb0dda00a401687cb0bb607742ec87231fd617a437486e719aa1adc59987fd15023ec411881c90c2a19243228a5e90971f2c43d843b0b0e15f43918feb082a00b437680290dd617641e385db0d0e1ba42ba884b19fe1f1435b851319e613fc5db8bd30bee2b5c5508b2a90971f2c2dc87231fd600b437680290dd617642ed81dd0742161c2be84150876100c42585870afa1c8c3e58feb082a00b437680290dd617641e386870dd215d460987c50d6e144c60384ff176d212e201883d0f5e1c4c01380250d6e1bb437586e917762ef415d84df0882097c33c86230e1220fa21dc7cb005a1bb401486eb0bb6077421d47cb8bd21c8c42587c511962a2c5478ce504621ff487387ca94e7079c0e348cb8d6e212c46585e9005a05dc39187c500521bb4373835106862a2c54782310492183c20f82a714e633a463080450efa2a041fd8b4703ce2e246094a7396661bac374867116ca2eac3248a5f87262f3a465c72310961f142f48a8b151e338411887fd21761f2a425c8cb1a3613fc2f480290dda1b9c54782490c1e212c62c48cb91962a0a4f2c7ff20463f9c8058a7307e1232e0168177119615f434385750a26161c1aa8351002200240078a5f13ca105410684ff0d162a945c04a838bd22acc57985e900521bb43738a8f0492183c20f802d0ffe4034811847907f20fc402283fb07062a0a579c0290dda1b9c54782490c1e3154425c41f10952ace39184ff16f62f5c58e8a8b151e31ec66e82312121232e4658ab315db17a455cc48120192ace2f4835506a20d2c1a18d1f185e01042048fd4919717a41aa835106960d0c27f8d1f185e010420488ca954b347c2018cf2951b0fe4539c41f0b7e0e7a52fc6ed0dd60d541a890970012003c5d18ba1041a16f454648d7801242323a4c9d714e203644834379851e09da1b7c3a107190d5e016862f09b50c6637686e71a1d0ab637586e706a20d0c152866684bb131415340658b0e15f4032841882c32e1c08d89cc80e712fc23b402d8dda1b9c014861100e61c8c124802d04ba05841568d3718ca00442f3804513a244b4681425d84ba00b437686e700521844124860f083e) (q (ReplayFast.packedGroup 6 0x161c2be8feb1a5e05dc27d8b9517562e9420c85f504562b1227dc43b0e4600bc06a86eb0b0e160c2be835506a20ef40898c170a4e1064061894511b2006427d4527805a05042fe81dd09f5050601780670282161c2be8415002200bc06a872306ba00b401486eb06a20d2c1a180070a4e166c31782a904fe2a2c53a8b088a4f1c8c7f5843b005213ec0ee8adf012513ee40f85e708762a3c5458231150233b20a0c02f103e10ec391802d00521bb437586e917722ef42fa84db19a205042ed85d91fd607741d08b531a05050621d881f005e1bb43758bb909b633443748bbd0bea1c8c01681411712340c697817716a607943ea44db805e0354391835d005a00a437583510686166c31782a9168a2a2c53a414186aa00bc37580d508761c8c1ae802d00520d441a1820d152a024c2cd862f0552465c5a240939a5e305c0f48cd080cf207c37686eb0b0e15f41aa834b083208bc4c34063903e10ec620821f19a1017e376891311722b2c53b8a52805f1c8c1ae802d0052017c017859a80bf018c26d88cb0876161c2c1857d06a20d2c693805f082a122468189d108fa0a0458a405f903e10ec39185870afa3fac34b801100260c64697841921c6024c5c0402f89b6018c001805f01aa1c8c014835106860aa431a802f00ce0c640ec8141028e1aa40a4402f86860d4406a82a909b6017c017881f0bce161c2be841509f62d1c5528643233641c227dc57d0b06122406a8575099613ec6918fff14662ebc06e8b4089f7190c3228b4289b7207c2f3843b0e4600b401486ed0dd61f1426d86331a7219c42c68d2f0f6a17647f583a11a0627441b343199fd614a2111c289027b125464d406380be00bc06a881f08761c8c1ae802d06a20d0c03187c5211a0aa40328d39196e190c3228047209a305c1d88047103e179c1a8834b05023f7c7f0812913e5019601686c880c71c8c1ae802d0052019482780650e460d74003813d00c6017c06a881f0bce10ec5ce8d270446052c156c2d31fbd088e21d8cb7008e140411185bf15160ab2111c72306ba001c5ce881f0bce10ec01687dd0fb2408c7f183f707f627441d880710e423fac60b822b1a5e3eb4668406581aa0d441a182a90e4600a406a85750b06132c1cf841f027a017c017881f0bce10ec37482231a4e34e4251864516b620242f985f516862aec3be806100c9088e06a85750b06132c545813d005e0d441a58a7502820bb41408217043608ac6668643160504f602f80d50e460d7401680290b0e160c2be857506a20d0c20c813d0b3618cc31784cb05522a2c53a8111091a0e0c0da892d141603645a141418e4600a406a85750b06132c1cf841f103e179c2348c9719ba33a40238a5e827b035403185870afa10640ba805f005e10ec39183510686438c6208b9d008204f465b8a2d0282140469387c51a720aa432289a68283270c51a811b16e104f60318175173a017c802814a827303242888148826f25844f3812313c504d6231851480c7018c391835d0dd21b9c09a8b8f0d5d04d6391835d0afa0d2c09e40638afa0d2c84081750276218421d80d500be42941aa835106960d0c031805d00ca3f141158cce80cb10ec0228c6504560264668824104462ed2031c1750276085a02fc0d50e460d7437486e70aea0d0c0c5805f00c604d409b81390d5e001c21d86e90afa0d2c0328b3f00ce27444a381630202002460b40678afa0d2c008816280c703542ba834303161c8c1ae806300ce10d400386970325019e031805f01aa15d41a1818f0876160c1a881110282040460b800d00c61c8c21d80d50aea0d0c0c7805f0b060d4408881410202305c1de85870afa3ecc03341b7816a00d20a0c02d0e463fac21d8d2f02ee1bb4374835506a2256c4a085bd077a2444105824d0631019e21d858306a20354088881f0e46018c02f85750686062c2f3802d0dd22e240ba8c17028204044a3895507ca3f1a031c06300be03542ba8343031610ec37485870b0615f41a8841500ce05d406484350222122c4e88947019a2eca0c9c2ed042d019e2c3857d082a017c01680290dda1bac374835500ce26a4007800b0186236c58d81b703662b3c2ed8b81009e30da033c58306a20354088881f0dd20d2c20181b50012300408082811251018e02f86e906a20d2c14089a080bf017c17d806280bf017c031c0d50aea0d0c0c586e90dce018c033813702721aba033c19302ea019c31b84fa80cf161c2be8067083113ee40f86ed06a20d2c27d8287133a17cc4ca44fb801e004c7fb81b51381018e21d881f0bce1c8c01680290dda1bac31b80630f8a34e43388d2f0bb23fac1d091871a05018e31b881f01aa15d41a1818b032605d42be851309f61e4463b814d00ca15f41a58163001e018c04944fb8e6a034a0c9c0d50aea0d0c0c58351069604d406482810b0615f424686371331017e06a858306a2044431b80d50aea0d0c0c5805f0b0e15f420c85830326406c27d8013036a124c58a44fb8b0e15f420c843b0e460d74003908d086a438c2c1857d091a2c5221ac6e90dce050409f86ae8327017c2c3857d0832207c1aa834b045e024a0afc5e71f8d024e376835106960a1c0498ab50bf22c5a049c5f30bea2ac202fc52d02a203542ba83430316045c017804902aa1d4c3ac87d70e1618dc06a85750686063c40f8723070a) (ReplayFast.packedGroup 6 0xa483343198052162a142c02906b10a0e142834505050966004810b036d06d6378836882ef0b4c10c417582c2291a0a0c21f1a0d044e5928929019a2682076c11d137503ae01e86fe81272ba4575868b15cd019e3da882a80cb18fc22f8063a01e20aa02fc1ab19b2117a017cb0d06d100b620f838c80531c8c1ae843b103e179c0178065191e00a41fd8141163a001c65b80c7008e349c2808fd4805300bc21d8065191e1c8c02f90e3005a2114014857d069608ac076402d8e46019421d805f13a23fac40f8d2f005a0ec460b85e706aa0d44668820d0126018c3b28fac80c71bb4374835680bf019421d806701d6207c02f80631a05019e032852700be10ec03283a11a06207c031c5e72151017e032843b0e4600b4375835506a23fac5c48d2f182e017c5458ced0416079c54a405f8e4600b45c4835506a23fac02f802900c6086c03381ba81db420403840679516082a031c06508761c8c40f8feb1a5e179c3e9880f0bfe16f4402870500ca10ec5478a8b0462071c676405f903e019421d87231fd600b45c485e70dda1ba41aa835119a208340498a93152e17d43fd402980ca207c21d8723005a161c2c1835506a203b408980291a063fac5c4869700260c640618373022a018c02f402980ca10ec0898c41008203b440f85e7005a00a437686eb06aa0d441a5834300ce333c0058c1702ea107c1fa87c71f9a0d9c8a183a102ed05d6017843b00ca323c3918029073e423c24a8b351a4d019e032843b02263104076881f0e461bb41aa834b0346087c1178067159603ac5a98ac302ea16f41e38d2e822703b4032843b002200240078d0319a2044c0ba80eb161a0d9a0d7c76d035103ae032843b005a00a437686eb074203ac0bbc5d91a5d05d6032843b005a00a437686eb03ba176c0494113887601940078cd10012305c0088d0317ce03b440f86ed0dd61ba45de8bb9128a0dcc29385f500b60e8446c801916a503b6032843b13a2004487140658e460d74089814100ca03b20a0c5870afa1064008841481db044c07680110b0615f4245800f103e1bb4374870723362c5459185f3164903b608980030e460d7401680290dda1bac37486e70b0e160c2be857506aa0d2c0bb8175045e1a5c0d7859b0016176c31781630282122c1ed839b083e06d4357821909ea1454118814702ca05f412c8bb1090603b212cc81f0bce0fc43e4871f219a011404741b58b06044c1a58355045e002c34b85870dd61bb4014802d035e176c1ed8723103e0bb410781d70e1d05d60898177103e212c391835d005a00a40ba81b5043e166c10b82ed0d521f2c1b982591926140466043738dda1bac4c34259805200b4391835d0b36085c17690a30c5e09642808c9710f6418a0dac81f10961bac56681b504b3207c2f3872306ba00b4014859b042e18bc1698b611a4506d640f86eb159a212c2f3872306ba00b4014859b042e18bc16982ed0d521f2c2808b61196505d61aa835106960d0c617881f0e460d7401680290b36085c17686a902ea307a0bbc81f0e4600b437686e906aa0d441a58343081206d46178feb17121a5c0098319090230dc5f7817704b20d5e2fc85f715510966528837314a905d628087ca8227044c0ba4141805e31ec40f884b0dd6160c2be848b18e62cd423f84951762136c3218c8a82271ba4373857d0aea044c0a080c7018a145423486af05a615f406380c50aea145454585830afa12343748cdd192e1404240901317850506017872306ba00b401485830afa0d441a583430282423463d859b0c5e2a2c154848d050229d42408b00828300bc2348a8b18dd044e089802f103e179c391835d005a00a437686eb0dd21b9c1a8834300ca166c317814118f60aa45458a7518de2d7c23485f305da09644f241418e460d74032881f0bce1ba4373857d0aea031428a82ad0d5d044e37586e906a20d2c1408b30805f1c8c1ae86eb0dd2035401783570226050427d8bce8283044c1ab881f028200bc06a872306ba1bb437585f309f62f2a1ffc553063e41ea089c141005e035440f843b0e4600b42c183510762044c60b81010dda1bac37483fe86af050401780d5103e10ec391802d0dda1bac374858306a20d5c1d88113182e04041ffc9590be625721abc81f02822a9c1ab86490936128c320854d080e10241ff802f01aa10ec37586dd06aa0d441a583430a5230bc5528be50fea219421a82a9179a28521abc49508761c8c1ab8499087a1f142948d38887b349c26d8d2286af10ec24a8357103e0504553854d080e0ffc36e87f510ca1b2a1abcbeb09b62fa20a0c81f0bce1c8c01481410a520d5c24a839f083e136c21785fb087a31822fdc1410e4614a41ab849500520e7c217841f103e179c251843d18a9136e01486eb0dce41921abc0d50282161c2be84db0832105421a802f0e4600a437585830aea0d441a1835709960aa41ce8a3f16b20ef406b8113129d14a6391835d00c913ee01680290b0615d40328b690b3510d62ba8343031610d457c44db89b60502076c723005a00a437686eb0bb22e540768cf682830504017881f0bce10ec01486ed0dd61b9c2c3857d09f610546818bb9217a149c1d0822b188201041b387b120460fd420f860e8a4f10ec391802d00521bb437585d9172a03b469744fb828200bc40f843b0e4600b437686eb0dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x2304613834f03420d241a98341033e23dc5f686e900763084505898d039a269247bc983111609d4519879091d31e3413d47b98342067c0ee801900762fb237ac8c1184e000c0d0819b033a067c44488e911ee24ec44589d11256245c0e886f50546306c49e8495073a30ac2508c2d0c6211cc23c89e523221ee24f2c38d0342066c20f807d0136306249eca3120691bd60cf819d11d2066c47b891d111624ac4f284f500060d3c1a082a901ee12548018c2d097e30ac37a838e923b000c0cd819d05a6046c0a38c1c911724ec00185850aee06840cd819f051203d460d891d03ba00ec0ec8bed0b6a16dc61e84cf1856129c445801912792476001819f03360a2407a8c1b121224ec51a81f103662fb4080891c946b067c0cd893b1182309c1a781a106920d4c1a08c211416222447b81a90ed628ce37f8a3180ee1b9c60c4a0b819a00ba484c19b033e276c06b890893a306840cd8a0a9277067c4608c270b0a15fc4e8893a93cb067c0cd88f7000606740a4893f023a30724e8c9d10342067c01d8bed184a23044f288c9000616140cd857f019a040460d80f7092a28c400c8a890eee122c25f8c2a946316141a781a10afe0d0446a848b145b130415348c98342067c536892b003223224f2c0030336067c4f2493b8926120c49d49d1984a000c0cd819f13a2279614480f5051e306a4e8c1dd0342066c0cf89d1111223dc4f28a0b846201ec04c8c1893cb0d3c1a48353068227944f4cbed001630840e291750edd27960139095038927460ee88c1184e000c2c2834f03360d242bf83530682067c066802f1842002c0d98bed162604042458c1b01ee125425f87771855260e00b834f034206741a9819f112e23a400c8983131a26940e682030366264a4d2c19f033a23a40cd896b000603d44d280d7183526360ce819b12d6068444b809913d22632460c00d00222fb446081dd13a12306006801117da004c001834f0342066c1a48353033e27940808c1b01ea09f446089f714c6080c0e6809915b627a603d8c1893cb00340088bed00260d3c0d0819b06a6067c444890911ee080c01387130de601dc36e8c1893a3004c4e889e513cf0d3c1a4819f04fa24724f2c34f03420d2400c827d118127461a7834913a1273e1a7834906a60d044e78013002230841018bed184a078c4e8c27d14c5273e0018585069e066c0ce83490afe0d4c1a0819f20ea334c5ff800f1976080c0f1898313b6242408c8101019a32646388a89029242bc07b49c5875e0e9c60140bf889202fa4e1c2c5057a076209ac52f0aaa04d2454c3c70735222e45480d711151e5601c803309c6114c18c426f84de098c04e457184be110431144d18576137c0838795016113362688571099910061af835d09c6131a0bdc07b063605ea1fec3fd08021fb24e0c1a90ed63f8c3da86ff0fa60f9c1b349bf8aca063a4d6c4e909c20e724d4c66d0cca12cc34249a788ba268680e836886a30d741c9835122f614dc1c0499d8b6a413a4cac4a108b9262639b87b6930f076419382bd005125fe2d081bc92fb08ac10b495d80662bd456c495b865e15940c649598752441a138c5b104e1255610b82190452089411f828491c708ac471494f888e181c10a822520e525261618284928b167c86d48e391c6085205fc265012a02fa4a0c47d0d9524b6115841c925313bc2758380922b1b14357491386561b6a307c60f04cf185c13390729223155418c84e309c20e021a8c3510ab60e04270831886ab15541aa48e3848e085c007822b0bfa236447181be92071adc31f48fb89fe117a471c2fd11c523b617686b091c7098c14248df88be236e031908491b308ac00785fd058a06fa457c00b03e222ba465c4ef0d0922ee2d88832917314dc18c48af83760c140de489b898a03e2447c229042d106e121880e882f106c2bd84168e2f1c5c3db487b87520d9a42cc5b703b5212e08080268d5319c435485c68ff713fc3fd403189e200c240fc3a706d1204e12085b10eff1dfc867480f84320bfc10a480d84860852404c5b10c2d15d6353857486ab138c1aa47fb87f21f5682284608f97090c0eb47c984861fda3e3c42d073d1f1616186848f3b0b8c10b47658b6e1d923bfc1d7042a0c8415f87228ecb075c15f821906421cbe397821881e70ca407987598abe063a39fc22d042d1cbe10a872384d20bfc14247218b62075a387c48306d11c1e0f985ab0bbd1bb611282148dd70e4c21946e98342067c00581f100651b9e0d0819b0db91b2e365836a8dbb090404c44db8b66136a365d01d08bd1b26250902a8d7b06840cd819f1292222c03e88fa8d531efc40546978b6e0e6a33bc243043119ae2af81888c9303941c8873f0f811916270855b0631187e2d686d30cc509c6308861704e2075a2ffc5e90a0a0fe22fdc26b173d17de14791828b93196c890458b89c2118c2654587818e130431884728b070b343ce457d90b208822bac55d0656198436d452984e6030a293c1e70b8e20340e444f389e6044227dc5cf0b91136e262839e893713cc3424499920a299c066897e88d318bc821443d8a6214dc23a443b80e201ac13580c0886b1c7c82d808f1a2e0392014c02922b1101e014912e876300a486a4373805244021acc02922510d5e014910e85cb00a41724355805243821a8c02921ad0d2e01490768687) (ReplayFast.packedGroup 6 0x66c0ce80ec8d0706840ce8643023a0c6c44a898b088218144db46438342066c4518441086e289c3018a1e866f066c0ce819f11ce047447a42d7866a0cdc27e84f9033606440ce858906a6137c0ba87f50b72208c83986b70c42289c08e89b6815b1a1c2bf83490d8606840cd81910b120d4c0cf80ad20e61a2416b8a2511a62e1c49c8b8517061b8417d82bb04be11043218abf14f205ac16dc15315dd0b5e0d0819b03220b5c16d83890236291452388ab0d06290a344c1a1032206740cf89b5139a272c44c88eb13920b5c16d86838dc20aec12f844114f2190e41286b70c4102b634385770682024c36d86410afe0d2436185b905ba02b22e9c11b0a5a291a1c4c19b033a067c47e811b11d505d637182bb09be401c33c40ad8342066c0c8819d033e28944698b87136a24e45c286e10a5a0aec26f8679107e210438485711706180c5ba8551086e1fd2049c57f06921a1c36181a1033606440ce858906a6067c4de86df02ea1a2c51288d3170e26d449c85530a5a0e2412f825b04a22e0c53e809320e6174c2ea8607170a2dac5ba84df003610fc03e87ef0e16054c0564389833a26d42bf83490d0e1b0c5c3852d05f6066c5128553063e067c49c81a111a61b7c0c8858906a62b3c19c8a7910ce40fc3208683170641cc1c48b850ba22dac21f84dd0f510e260ce89b50afe0d2434386c3170e14b4344819b144a154c0cf89390342234c36f81910c86137c5be87f5087e10dc35b8b6b07122dd41c98d0c8d07064453c8825033e24e40d088d30b0a0d3c22085710f5216e426f868317092b3e0cd8a250aa6067c49c81a111a61b7c2c28191056e0aec53e8b8516222b345c18441156616e42eb862316d6208c26e87f4959b16241a985d320e51c0e058870b0e0505d60cd819d0d321a340ba468b8336067434580ed81da28aa565c1a1033a0d241a9822f002201aa564cc1d081232a2563c60d0d652b1624f90fe95870e6c1cf83a1092a269a55dc6fb08bd2ad62af818a95670b243424ab184d6030a554c04300012a9e0238d0a954b0e74222839e954306ac2c68a978bde18fa54ac62f0d652a4e006837c951f14c420c4a8b8ff21d9a544c6f90e663f6c0698a85824609e2541c3bd073929de3e883f894eb000c84c4a6d86d21ecc8058a528acb159436d491188fa4212122c5310702112c4884239848a08e414244138022104a52fca5307ca0daa466c1ab119a09e2322c4430c6610f431991090c8a11d252ac36707be0e32529c47f08bd0e061ad838094a317a427f845f17b21a7244bc5a72191017e2bf8577112e115c28a851300be28fe12487f6947716a41dd859d0bb928d6001806a80bf15fc2bb889708ae14542898193146606840ce8a9f043613d40228c470902017a519c045008230621b7c36f06fd28c616990109417175c1e8425d869e066c1a0819f01ea097407b49f793ee00f40218c1c93ef306401f8c4493d31b4c84f49e7839609ec0bbc23102ed27962d882430c25276e2f2858c93a3128c80149cf869e0d0415449a5869e0d0415349938d6e01924c6c19b033e031415180f4930712841478c9a914f1284147900280f306840cd8081010a01e4453493d874207742ef493b8b0a06842c4819f006600ec00683d0923b071c64a4917874200d247bc6b7090618fa46acc9d07522fd2460cba704f1225e445819b033a23040208047008a311460c8c530272032463181470bd20b4c46a8897189123560d0819d153e311c1218859042a0a2410d8bb49183222c2bb85890866066c0ce84f5008e01146228c530272032463181470bd20b4c44b8c490b62090c30b86c7114b1a7c542884e912f066c0cf8ffb1fba317c144828f1886130407d488b8342066c124809891132fcc0f18c6a8f73092410c46f58b5a18c42cd42958b1215fc20c42758bd23ee2092c6b7221902ae2c281a1033a15fc0cf88c10156225c44480cd09262352055c0ab024a003c4f341b383b216142bb85b50b6e133a055c1250012230400180ab17fe040463881b3033e066c07a8289206106ce001819f033602ac460812500122ffc0808c7101ea006400785850aee0d3c0d083490b1215fc4e7827d13ee298c03b81cd0132313a055c003024a003c00481b30336067c37a801904ea03341b487af1f6202ac5f980f505121ee4452829503962fea055c1250006003c00481b30dea00640558bfb0f720a560d0819b11160d3c0cd8349052902ae13a8003024a003c00481b3019a0da43db876d03560bdc3d78fb10dea096c00c82b7069e066c1a487b9114a02ac14ac07704fa27da055cbdd032202ac3968339052a072a452c1a1033608c403c809917e109d6092800f04e9222e36e8bf08f7306840ce86ef220a3f8c1fd806f043606aa37ac1b3141609d60ce834f069209f44c941b3833e066c5fc810118d603d400c834f03420d4c0d98a6313ee080c0e6809915b601ec62341b3869e0d2413e412591820d3c0d0819b033a0d241a98341184e1bd409288a512d61ee44ed8a0b13ee06cc61041258dea000c1a781a1033606741a48353068209d4169891d028e225c4c18c1d0f722fb4092800b122e1bba13ac6f51182309c0d0819d11ee225c44580cd04ea24ae5c5879091ef1bd41a7834906a60d044e887b911ee309449d89a513060a244f44917a2ea308247bc6f50f72)) (q (ReplayFast.packedGroup 6 0x27d40b5c19b0342228c1a7834902d601240598019050e06b44ec416b869216242bf8353045e10742cf81ad06da17720b4c19b033a03344b440b18d8a28aa054c1a1033a058408e8895015226dc220825f033602c44de86df02d2152419b80930b0a0d3c0c883490afe1b3c43188650e12188c2dc81270d8603b429087f509be1a143444127869215fc48a40a98336067405889bd0dbe05a40d08161023a22542a48337012616241a9819f20e6190c36780ed0d5e219443385211a6a049c3448acd0ba202a44c041278342067444a81910576137c3fa86bf086e29e44d882510c0e262a058c169034206740b0811d112a15240498585069e066c0c880b1136e18143018643131626c404f816b01da094403d843718b6318c37086d318be1a0434486730cea2612058c169033a058408e8337012616141a7819b033e02c409386890cb215344d180fb01ae32343698680824f06840ce811d112a262c03d844104be1b940938549066e064426f816b0fea1e943c388230eba08d4311817b0b7a035c8c140b182d205840d0819d023a225422086e50a920cdc0c8860d136201f40b580b10d1219642a689a31366035c26b872a8163137c058416b833a0d242bf85210d8a26ea058c1a1033a2254220825f0dca16140c885890fea1e942b688230fae2afc3118427016216e42dd8385002e0f644d74169834206740b0811d112a049c19b809303360cd418f816b02d20c6c18b89bd1316268c3028659136e1a2422084d100321bfc4c08775039a071467586d3134905860cd819d066628940b68b8302c20c7c18d89bd0c0a2b9a0b0c19d066626d40cd8a2502da2e0c321816105f614b40cf893903da2e1426f82bb071206844698093032205bc4de85530d9e219443387f514f210dc1288b750c0e2b9a0b7c1a111a6066c51281910c0a180c5738b7504a2154421b87a882db067c199893903da2e141c4819d136a0684469819b144a06441a4857f0a9e097c15d82fb056e05bc0b683390e5a0b6a15bc2fb0a5a110412f84df05761ea42b6816b157e0b6a0f6c3890666067c49c819d136a0684469819b144a024c2c2834f03220d242bf81ed056e0acc53e8b37159a19645c189bd08821b14340858302c219045b5852d09ba0ffa1c4c333033628940ce83490afe1b842a741ed866615ac2b38389033e24e40ce89b50342234c0cd8a25012616141a78191069215fc1a983390f42400439684a910a61de45b584f914fa0064362868502c216e42e8852d0f5607b45c181a3088217d40598ac1009208ba27cc3330ad6159c1c484f88ad7066c512819d063e0c5c4de8659166d159e0ce8333136a066c51283490afe0bec2a7c6c502c113e60cf8939033a26d40d088d30b0a064419c84a90b062daa254c72d0bc50e260d088d304b6097c53e8acd17050cce04981a1033606440ce83890952046c17988ab0666159c2b584d709ba137c51e8a2f148a13e42a689bd0a9e174c53c825b04be277c2ea8a428ba716140cd82b70b06277a2a7c585069e219c36686410d0115362c2834f0cae1a0227cc19b033a0c4418a8a110cb226f2199c19b0952046c0d088ab05e60e24049834f032206741a4833313be006412d82b709f226f42a68a430dca11042a783111422196452285bd02a602cc3948a010ef21c9c7e5454f856e096c00c83390e5a13f22a6c1a1033622ac0c886030c0a28dc04f89ef086e2bec1898bdf0e0513e61c482b70342066c08d88ab04b6006417981910dbe0c5453c833902a6219c39680b30ad21b3a199c19b0952046c0d088ab0712024c0c8819d069215fc27c854f06660acc15d8a11148a2b3452184410cb226f434586410cb628f42a686cd10ca1fd436285d28d17161489046598b0a1964890454f8952046c0cd811f012606742a7831306220c544f78a11137a07343028a430c86291c4d286d31a6a17ac2f98fd48c870d242bf86c48a9f12a408d84f90342066c4558093032206741a4857f0c86094412f89ef148617543038605145e28dc4de8915087e153c36186cf0ba62e42321c4a90236066c1c481a11156064427c82f306721cb42f18a2f0baa290c53c885d069215fc36284a90236024c0cd819d0ba6291c3d585f514022a6c09b45d58b120d4c2ea90728bc7006c21f84fd82a602ca27cc19b0dca1b8c5218acd148912a60ce834f06920a044cd42d78c5e1ac2056c1a106920d4c0cf803b006a07fc2f140a98076006460a40938aee0d0434380930db602b432c865701520b740cd819f01f615fc1a486870d8628945c38b7d166e037435b8c8081531a1c2bb83410db619042bf83490d86066c0c8819f09f2140c27e82d7066e03b437080a9023a190c5048a2309ae1fb43f384a881531b840cd819f01f606840c8819d12d222544d189b301ae0acc18b84d7095232043f487e50d761d1c3cf87a50152041a16bc19b033a1a2a056c0930afe0d2434386c30336067405682d70d1704a4091869312f50b5e343857706821b6c32081a1033a1a2416b868b0c86047444a8441086e26dc30189b08d170cdc26f82bb0afe0d2434386c301da1b8427e84f9034206440ce858906a605d42dc90730d721ea4341811d112a097c4db46838342066c451825f144d0b5e2bf83490d0e1b0c07683370aee0d0436d86410d060b5a344c19b033a28a408e89b881db) (ReplayFast.packedGroup 6 0x179c0928cae824f1f541fb41258432090c64a80ed8522243a059c5e5024901fe0cd819d0296024c058886100fd02c665481a1033a0fec564840300de2a7c5658c9880ff066c0ce814b012601fc65485e70d6a4432054c19b033e240450b80db148101fe05880a905e603b436380b300fe066c0ce814b012632a45f18585069e06440cf86d3195e1ac42ca85910c661a040938ca50ce2187430d8a4511fe293429185eb0ffa20bc326864b06220acc2a184d70f51049e30c819b0bb204dc0938a04826f0d3c1a48280824f066c5038585033615fc2f9863713f241444fe40a981da02cc03f8619033606740a58093195216141a786d3195e190c51586b10bea16542c889e30d0228a433880a913e903b609380b3833606740a58093196a32a435b819b033a052c0498ca9196a17942bf83490d8601fc0588be3148e28ac291869905e6293c05982d903360684456825f03220ce43ad8155009e014488640b3833e066c48082b30576285c32c8a4c813f08c40d0819b083e02ca03fc093033606740a581a1069215fc03f86c3196a027c09b8a47145622b434c8a4f0c0a180c07680b313e104de0cd807f012606740a58cb502431adc654409f944e290c3498a4a80ff049c03f809e81db066c30186431471027e0cd834f06920484301828113f501fe049819b033a052c1a4857f01da245420f81a1033604dc302809f188a190c456807f13e102ce04f80b2826f15fc1a4819b0d8a292a076c6b50d5e107c049819b033a052c0d086d3195e03b4622809f0c0a093464a89a50522284a076c34f03360d2407681210c0a0a044f54121869e066c1a48281140503b61a781a103360d2403f8281113d02c6049819b033a052c0d0896912ea224405889770c8625ec3498cb50d5e181430180ec816306740cd80b10c8625ea076c963013e25bc059c07f188902c630c819b033a25d44b4814b012632a42c2834f0d6a1a4c2fa8cb512c21abc36986b1195e16542c8868112f219c44b280a9994a2a6c2ed40938b0a0d3c0d0819b032206741a4857f033e024c0b080a90252048c4728891016225dc372825f088202cc07689bd024e0c5436186cf12f6218c82e85210e121e9431184df0b721a144bc40ed82c202a40948123016606740cd80b112ee04ac04980ed033a06840cd889108821b940c883490afe1bfc362897b0a420bd42c687a70bd6214c36040ed833a066c0cf88e509ae137c4b9854d12f102ce0ce81610152048c094819b069215fc05982f50d8a25ea059c0a902c204a4091819b033a151c4de854512de18344b18313033e23942a189730a9a25e415d81a1112202c44bb844104be04ac0498191207616ec4b5839302d634547e0838a8163058405481230252066c0ce80b10a8e15144de860312dd02c60b080a90252048c05980b1033606742c4835320e6190c4bd85210dc216e40d08891033e23940498585069e06443fa87ed0ef61f0c076896b00360ed41b0812112f22b34340803b05ae3052090c19b033a16142bf8637092625c2076c19b033a16241a990730b720684448819f11ca0d3c1a4816d0baa25e44af801904b63f2c39389648167066c0cf819d11ca137426f896b02da25e2058c0a9033605840948123033a190c4bd82f50dc20684448819f11ca024c0c88569086e10fc4b7896b0c06181c0b689bd12c625e418a82510576417a054c161012606840cd8191033a0d242bf8337015225a445180b101661a2415d81210ad2110421b8a27143e180c30386c5137a27b4076831d04a20bec82f412182c20cdc059868909be02c40cd819d015225a429181a11146024c0c88121137a151c3fa856d10ca2afc09b86cf066a178c0d68a1b003217544ec413782c20cdc059868909be06440cd819d015225a429180b1024226f42a387f5104621940d088a30126289c5e88570824302c40b0833701661a2426f819b033a02a44b48523032205bc2b68abf0342228c09b8a1f0242181432189ed01da094403f86370bc602bc510817b143504860cd80a90162058419b80b30d12137c0ce89690a4606440b787f510460484513868302be188209bc0b102c20cdc059868909be066c0ce80a912d2148c0c8816f0ada2afc3fa8823024206844518585069e16241a986030c1a289c34181370c46178c2de8a1b13b206b400b83d904161bfc42c879111a106b655f84fc82df05840cd80a90a8a287c306821882d71b4c2c28577069215fc263863302d31b1435841378b7202a4341819b144e058419b80b30d1206744b485230342228c04985a50c8615c4076882310361cb442987ab0c6e17cc2fa8a2113ea28740b58136816702c40cd80a902c206740b780b302d2150c2a38a230a9a26f2058c19b01520d242bf86e1016102ce0cd80a902c20cdc2c2834f09b213745108a1b02f61a140b686830336289c0b781a1114616e42eb89d9003202cc39688230c4505ee0cd81a1114606744b485890afe01240288763143905b62c4835302d905be0cd81a1114616241a98441087e289c50d816d8ba241ca0b4c1610336067405489690a4606844518337032216241a987f50ada216c55f8169144e41cc56685d113b2286c12d85e282d305840cd819d015225a429181a111460cdc0498585069e0d242bf861904be1b14342868101da169c3d585f30bea287409b81691442))) (q (q (ReplayFast.packedGroup 6 0x1cae39581a88e4b1db4392417b88ba05ec3ec8fe31f9a06ac2fc836a8e570774394d16d04ed1c9e3ec87e31fc61c963c988cc8e3b38c471a871b8bce1eb47d74707808e3f1a381c8050eda078c879865b15011c0647b8e428d9b127c8384659878612d41ce461d8ed606a21f3cfbd0441077e24181de870f1b3c3f1883083bf077c30e83870d761b3433a865906c20f9c2f185910b1e168c70c8c5b211e031c25f8073085210b41ce84730a5e0f0c18c46e385a62eb21f3c5e3052e1b8c3db880506d60f9c376c78d210d1b8e38286cf0392389c0f188d71aa11b3e02380008d9b1b343678658805f0e741d0802e8d9f12542f186ce8dbf140452946cf86c2163c2d185531aa20e740f183a113811b362f886bf8bc639722f8c5f120e11aee2f18e568d230a5c0e486910fc11ae622e87e30d5f1e4c8a5438783be120c1c346998752078c14887768d07432c1b443878cb21a0c33a8387052209dc2bec7910f6a15f437f468b84ee1e2c3c88fbb0f6a1bfc1c883e106d50e1e2c985910b1a20743da87cf06d20ea42f18e5d1aa21a2c24a84a7070e386406384fd08ee389c27a907c8d1720142c687bf07220f8400046898752078c1b487550f5e086c7d882150462071a343c593218d1a0e33a849f0d0617c62f8845c8d07127c7f3858d103a402c3df845b07ba0e4233ac5e31ccd19ce0f190f3038e196e10d8aac8cb3178c721465785a608c45fb4313874e0c4a326c52f0631192e3b8845c8c8711042a88949087d17c63ec8fcd0bfe0daa2a9c3c70739077e1b085a303be17c424185528c43416c07145d38a02011c7ea45538ba618842f18e5d1cae12f432184bd0b22163c13c837904ee0b4c70c82890432154c84746438b1e1e443da862386d20e841ce46218c42390a2e9c58f0ba6178c72b861f1c3212441d083c7005e078c6a8461f86f21e442f9c7b5201e297c37f45d38be6174a2fac27703c645d43c44491898a0e72247c4910af2123a2f8c3610b4638bc71a84830be238c425e84030bce311c5bb87b11f9a408c2fa8e1f008e1bba2fac5910b1e032423984770a5e13d428783f1083e0e5c8bb83bf063117c620189410b2213d427f85011c72387c36982ed0d650ae60f281a883bf0d842d1861d0c46120c2dc81df0bae1b4c15c87b30df215f61f3836a857316442c78fdb100e187a0efc6411fce20142c6881d100e1db43da840306d20e9431f863d035606a417c82b90cf2077c2be88388bdb190c2f6836b0f6e1ecc3b68807152e06aa2f6c5f10bda06ac2fa863e8c873f9c402881d100e1db431f85f90355188e72184830c4316442c78b770f6e1ecc3c9880711ee391c369861f8c7e18f435a866f0d5a199416988d08c3b38d430dc5e70b1a1ed489d4605808e1bfa300c3ef128117fe1f183e7157517d640387688be711f47218b770f6e1ecc3c9900b04ee117414484950881178e2f385db880620722ebc5e90bce39a22e9ce471c8613fc20189408ba313fc2f4900c8b9307941d3802e8b7b201414785a78e0a3f742c5c1770395160e402856d8eda06ac10d82ad042d15ae31e8569892a0a242b3c66f0cd1159613d869f05121b1c33645538c1a19b22a8c22d0f39153e28b805880c7018c31e450385ba140c808454d844e08ec10a42af808a0aba2a4c1f112b907360238d128333065c0e640938332024a2a3c5b3135115160228fce8a53179c86f44078b52101a0bac19702e909161ad824486a316841a8451d808a415a15bc443056d146e01e86f289fb002485944f98eca2162279c2370dd9082600481b683db137c0f6420784120d341034073818e01ca26cc813117513462aa858a8953011c2ff449b8b3e1c1a220c62f208110fe317861e884f090c404441d8b5e447a1ffc52d0f550f4e2db839e876b16a4454432f865e15921c5c32f137d0e262db839c867313bc2c14337859e126a19ac35b12510cce27285c8863f1154294431d859e13ca18dc5a122f50c5629d8ae4862711f48a4849f20510bce27a849508ed0b6e1d7836885b30b2c08842d786ba16dc2cd42b78af61604222872485670cfc1a682a484bf14742b7851a847b08f40ed4251894e0e3a11ac5b50546076a0f6c2bb0cf1073626f82bb0f45064608d899a82f71c0422e416b8336067c00180f682d3127c82941618da62a52092c5a5219104863cd885c815706840cd8a3711ba01ec578409f8c6212f423b409384be1104413407f993216142c488d507a602aa02cc861024a066c0ce814b012632a42f380b100fe06840b58c91153e30740208161024232d435886b50c02204440a8fb10e3a1f3c1fa8059083e066c03e809f188a217c48e4121833606740a58093016232a42f3910d033606740a5809302410586049819b033a052c0d08a9f183a01040b0812501620d242bf819f0e3605ec49b8943032205a465a417b82f600640058bf4835b0b7c3cb875283230d242bf819f0d0e1a4c361894682f707740d0819f003205be0198bf482d704940cd819d0296024c65485e701620d242bf86c50d6232d435b8601216e205a0b0c57f0b1210540ce841900220684034821b0336052c0498ca9153e32442f38d06824b066c0ce814b012602c4654834f03420d242c4857f06a60d04092862f0c621b0c65a8ca30d6e13fc5db8419153e09fc5954125833606740a580931952) (ReplayFast.packedGroup 6 0x3e6c0648efe90bb3cc40648ecc874b186c24189690e4a1cd43da87cf105a034c06888dd06d20dac31f863d032a14b417d83a5080a1b8415d885d020e1d043a18853207a0ff41ff8155084612a242ec7bf0dfe011c1f081550466224238ec4831351047e069811f04f10e8e8c587d682eb11fc0ba83a706d21ecc3da900b0b1a294c1f4868282eb186c23f81750746167c38e8eb9018a22b477f471d9306217449580451cc50e8e1d18e87018a22b476643a388fe115c4c1885d1e2601143bf871c8243048416f417588fe1c943938a2912d21edc4168ac514a611741d1873506d618f42a1851f02ea0342522c04713f1207e1d3847d103e1ebc3d987b51f76402c2c6845f07d20e323e2c0010f89290e023850116921b7a520caa9084a1f44850483f907e3fd251cc66f0ea528de0168fd8945f01047e34a2b8e4a235a514c47f1351289e2f38403181528966ea85a11bd927c64f88ecc93cf1c143c989e69447168473889b720fe09da510c28f1e25287e16987b8943b120c81045c18906170250dceb3018a3be250bc1e5035205de3b387691f623f6c8d2817704f128467ad877f1cb928262b1818a940f107c89a4a0390222762500cdfb0b3a37a24ffce270efe3b6a026c48301a601341b549f98dfe25a24fac231013127c62d08ee693df38643bf8e9493db087c0d549eb8e621e224dbc58f136d278e16182a493bf00cc57a8038934b163c4d249d99da61dfc71149cd8eea1e444f349cb9d861dfc70f49c99e161dfc71649c1808623d24dfc0c51dfd26f613690729377248c2d08f7e937338cc2d08e4c936f090c10a81b103ad26d633b8dbe936712044ca49b18da6090c138481f88fa207a4d7c03f0dfd26a65c58968934b090c20d821503ae09a411749a386f23fbc4a3499b9fde09da4c9c71f01152646099874f0f211e8e24187a293173b0c1bc8e6c8b4f169c4024989890617b24c2c28f0be926060218fc692f719bc2e34979900e0b4c27a8a870c7d25de64d82911e4125ce37f897183ca1dac3ba896f834e196c8d2496b839608c43fb49698f221dac466494783ca251a395c58f0e56090c4b2c1db057e075a4b1c0b50065258627a901092bf02d4034495d81aa032a4a4c6d30c21251e14781c8928703fc071429b8536076a49ccecb018a3a1249bc7f705da2b1a25bc4b7087d183e2c7860e925f03fc068477f8dce1dfa495cd291ec21dfe2c782410efe20ca494c1d703b60afc10649239e3e167479b417b88fa05ea073c04901cd24761d781e916a520260f483ad1011245615181d8920301240738e4a91ff0b742f28fde91ef07743bd48f580022a243f1845e91d707a4473c6ff0c39239666c81a891bb0ea438748d78bce201244ac3fb11292356273810e914702d400188a291a711f4468c501008e2aea456c501008e22ae2408aba9153179c55348a384120b6616c8036907f26241b54803907e00ca3d8c8030f61227e12480a084cf163c369826713d122662508390912b0e841be4891a15607b2433c2490429219637882da90bb1bec4ca484189420e3a41fc10d022213c401b448b89c2122a41cc56f0af21322413c06900da14fc84047878aae45f2199c3b503f6075c0ec83330f0d209625f839c904707940f18d4e90371adc528481580d23ff4038444f80060f1c01c4307833a06840344305860e0c142278347060e0c140608068902713fc4c9469d8d6e1a72408c28f0fdd20260d4892f07191fbe13b8bb50f16086c7d8911d04291d4e2c8858f0ea5039e14180e68fdb42e41b540e78906039a3f4cb670fc11f5e2c7872c8fab011c36787c59f8e1f043db8a548f570ea488247a98bce1c1a227c071089e01a2395c58f0836090c2a681db04321ca6190828486470c8419145f98b22163c3d541918ce2103a094c5f9025225940918a00825304a40c845f993222c4408e89f486470c8c42c41df86024202073c59106c2039c2fc81df0b460e243d4872b0f8a17b439447c59c6a383471b879d85261e723d5c4ad135a11ca3d4c0c7097e1dc23d3c82d21091e8e49582788d571b4c3554763960627cc06c891a8eab19b43e286628bf3077c2fc80e68d771a2c4ff80d7124517e61b085a30f4e17e43d14675858204422fcc5f90b221eac33a80c708e613b43aa80f88ceb17e43d486748d17037406d88f08ceb17e435d86750ec6129c34547ab86c216443b880c70d7619d43b184a705261a2a3c6c92101b227f23aac2890eaa2ed23b8c4730ee211da2fcc5b90f1a0a2448785e90bf11ea633a82930ec51e9e2c7870d092a0a2434586ba8f47163c71a879d0f430a24386479d8bce243a3cdc10f12411e362c7870c84cb099406047878726448a3b8c52f09250e2625683c307111cae2c8858f097a0e241e985cb0b9e198c30681d68bf3190414487710c7e18f43958277176a0344069879103da1ed441c836b10a617e41ff477b83522e343b44771916e20b23b2c15100e11cae39a901481cf077c07385e30e53316c35fc24309f117c63b687930e55039e35f8361091e077c35d83610b46163c2f887630bc6039c1b48b130f6e173c3c9872881cf164c2c783a10752354400481fb0072076407380068ec7178c70c45f1894217c22e0cfe31f9a1fcc0d483690b8218f23aecfe50c7d1d5610d880c8ea71b4c33247478a020fda396c76b0f22)) (q (ReplayFast.packedGroup 6 0x294465f86be881729440458f4f14a2022c02689b71e490f9624183b3880a20fa0dbc46b08ca2c82026c81107661c943db81a30b1e2a1c141804d0e3a120c1d0836b073a11ac2328b2107ca27e2026c9690e6a1c943db81a314a20d84001871d09060e8406880ff020227e4026840b0efe35ec0db8ddc876729141d98a510116181454ac0c91de118160458f8c876725a430283b292030404068440b920236a21d9c9690e6a1c9441687b703460d842d185b901161c74241836b01a6034431f8439081a102c17d815509ba04041d94a87808a27e2540c4bd08811d961fd876494fb100c2f3912c94f31ed43e78b6f06cd294623e8601949e2944300858c949f11f4527902094ef324435f4a5f8a6614524c8c99104f529463da900f14bd293e00085ff100918062ff8600949b26dc7214a4389861f1a511d0710f6a46224b7c1e512dd284632d81a693ff086c118919893cf1dd40e449cb8f620daa186c30d0d592726169897c937f02d403543338666154a4ddc4030bce26e62c7912c93531d3409947c38f720924217813f01411d5e2c7804522590ece3ab87c307651b8e3718214906b128c14988350fc1260e2c788ec896712cc1e2c3c50739103e33884a3081d23b63f187b711d925e623f858f12471ed480788eda2720da242dc42f0f72297412480a1064a2ad242bc3c3106f12cc1ce43ab8bce0eaa3a3c74313711cae02387468c57120422f43ab8806290a1d2c047084a2aa453b418b864a062a1d1c4a1075505d61f5846081171cac2d0808b02ea0e947bc80c71d420e8c24e88570bd23e1c4db862b1e923e141478671094e279c41b864e90af1cac2d0808b02ea0e943838a028e57022c1d283a3125605d41d1808b074a3cc406489f1008e331c3958f1304a70a3c047c6ff1399022e1d183a50116168404788090bce3f7c16982190462215c063825304923832129c5e70b1a094c02384252236274a42bc3a3074a023c04585a1101223fc2f38fdf05a6243c144858d0f7e3cd442b8f0f05223ccc3dc84411c62125441448578746022c2d083a5197e1caa404c8090192031c73648099d920314741408f8f522024064808b0b420e8c2f3858d1fbe16f43df8253121e0b4c4e58219008a08c40474809811616841d283a3197e179c2de872b1e1d022e0ba83a50116125c3d488548117022c06a83a502ea26dc2f385bd100a3d143c980c90d9e288a315c385136e1b4c315862d08d610fc22082c3054a091c37bc2e9043118b62c891248c57167c2c7856f0af6183c4a786f68117179c1d18175074a3c6c0648ec50b7a163478589c904a61f3c045456993d2099c315862c875716343df900f113211841f58fc6874b0e8c0ba8591075612741d285690b423a1c24080c51d9a1404281845f00ca404479f87d90d6a0b4c3f986ad210a1b4c79e4569893a164478f8ea1018a27c4240850108be140c03290110fb23e1c35a82d30e621fcc356897d1fea42143698dee874b0e8c1d583a50b42331c4c1872b1e250e960ba83a30756260c1d285010d9210942b489c8893b248c2cf89ba874b0e8c1d5817513e212844c183a50bd212742b4c9b71e91127678587c91e450eae2f383ab0ad212743fac50115711d0e12489fe893b16842f383a30e86031455c849d09fe3b423a1c5e71572127427f8e8a8ad3179c0ba85910b1e16347f3900f100e120455c849d158a41c431e890f09fe15a47c445239cfe0314762449d890216447f38ab912f23f7a1d5c4a10bce0e96240907087470e9451583ab093a167444883a3018e26a45088f9a874728ac1d283ab093a22442ce8eb9008e0e8a24ec175074a0eac24b8a4510a9125e06480c51d3910de4df8eb8875728ac1d281750e4e0eac2ce8ea10902031422f85011dcd0eae4b48735032a1c9441687150e4e28ac1d288ed018a120406880d308be117431f863d0a46125c24e86e105762934402868f07fe215c42d87430fea041c1d581e9004a10dc4044a4d8a023bfa476c725105a1c9c22b8a2b074a1644065848108be18fc27a86b509fe23b475f4a4b8436291e16988c0945312048564a11808e25ca42acee3018e39c21d2c9690c0a28ac1d288550b3a28440648edb13463bfa508ca2b074a25a437f80450b3a286c50889a31f35215650d8a2b03821f5c37f8047008a21540648a1094073de40648ee6874b05d41d28a1b12d21bfc0238045140603244088f44874b070450d81750fae1dfc37f8047008a0e940648e4a943725a4250900f0dfe11841f7858293ff086405082d3206527be1f4846093b31e4413d867785a619da047c42510520374047408b808e163c001842502ce0fd4045808f07f6028c11882150432203c0ed81d704d208bc15f834b00d52696212828a874b05d476983a513b11cae39589a490a342ac0aa4197832e03240638e76832f3bdc0628eb0832b06540cb80ce8fab07b4555810682eb186c0ba83a709060da43db87b30f6a1cdc3c988070b1a034c13b82790c7e17a417d83ff062221443cb87d505bd0e8e4b989a9018e27bc1d18e94935328441d18f5a9123286c06480c71cf1215676d89ff074b1d843eb417582ea186c1d2848311222154495859f1f36031c75c492b9e62031c7434855808e1b3c37f86ef105a1e44398863f0c7a09dc13c80d301a20a4c16e81ed10aa0ffa448c85d0b3e) (q (ReplayFast.packedGroup 6 0x1a3423f87250fc61edc529845d06d60da426a85430a3e10e41fe43b38b5e1d6c1d982d70fca1f0e14887c30e0a1e4c2c5c58b1fd11f964c587c3155203bc71b47cb8f963fa416982170432086c11881a7207245523e5c78b0f123ec47f18a1122a91e861498f668eb71d6c2d78a228eb71d6c1d987658c363c4a3adc5b70f861e4c3d082768dbf0a4c2518bc88bff39f40628ec28bab3a1c0628ecc876716bc1d987cb05ae0ecc02480050b36035430d87c30f26421c2ea8f66886b059c21a43b38b5e1b7c16b83b30f861e4c41f841f08fe186c02485ff0eca03143ad80470a02294c3ee902307e610148a58d3111c638123adc0ef1c4d17fe02285ff20410ece16b847f0c360124001875b1d2a13e40628de107663b6a3adc47f009200142cd861b0baa03143f2850114a61f647e6836907421d6c1ce47e599521afa3d2c10101c51e662028de08dbf16bc3cc44ab9e0a031475e43fd89561f943f383fd018a32c465687a487fb321464483fc84c33b740628e9681d309842a981ff01d2113a16bcaaf0dbe16cc024800505ae17a42cd862f1a4a03bc35f8e61008a2b02553c0410dfd0b5e55786df0c362a9c36f80d50b660b5a560c2531ebd2abe36f85b300920014557859b0c5e1f2c30d85e91ed20124002859b01aa175255fc77903d51e6e06a801702021e6a55ac9eb01a12abe2d98798955b17a479a4aa78b7a3d6a54bc04310212a560238a778a022682521c5b314850c161828280934300044d04a6d87de117a4d0c7df0fa234b23d1d037073d1b7e2d9861b009200144d0849107421b7c2cd862f11223e8c16e87a28dbf16cc4d0849107420124002859b0c5e186c062847d0dbe3c1c27f8a6c9343186c7598a770b662682544c5e909fe11f480649a18c363afc2f487988dbf11f44d086de8a9f0d042bf834905de153a018c5b3018a00c253bc04914bb16cc002904e949b07740d4496f8e0a1db44b7457d8f6e15f2511c7250f85273e14889b68c0b0a4c30249b78bd2243a4b1c28f05263d7232fc00312c50b5e02485d505ad17c62f888048bab1c3412186bf136e197c32e81d70c2217541ce475b8eb626da4e1c4bd098a3ada4dac04302ce26d437c49b78d7e273c38649a98086059c4d486f88c972db4251864a811f010c04749b58d3603924c5cecf018a3a224c3cc4911c636924c1cc6d11c636d24bcc0411b7d23d6177805883e31ba40f848b7855209c432e859a915f01140208da490b73a2c0628ed0907f11fc56147cb851e22dc3e1c47f11d91c5e1d781e705b61c5c425479f845606fa3ccc47f14461632130c1ff078e0984227431d8a0a0fda130c31d0bbd07c6457917f03e22abc0ec81bd04c20c9c4e182848f2f10bc1da41f383e61f2a3abd14503e606f44c381ba8053270c01444f991c608ac18342358dce090427c40ef81de1d5a08fc291139900c60188235023e136c2b191788eb703c4386446d88da166a370c5e70806011c5cd46059cf60a3c76e457d8806011c1b38bc10a5115261478fc8832b131425e80ca809b16cc827404980920654045804d018a1524778404d811601240268eab0a9301340458049032a1c6c2a480c5018e3bb22a4ce7301923a9a0cac195018e15242be86050d1b1c9c36f4605809218122bec08b009206540638f8d08fe0124045868d076615f46fa468d8092022c79442df8f121fcc84241958092013404585491d5504ce10d8192823f136c0188097046902fe2628a5c8093047c026858f06c21f0c22b847f026625e456187370f2620ac13b9153091e034c068819504f218f415d831109be0122053c5910b1e1314334404985a614b417a86e10432085c41f804905be1a343068b2680931e643cb87450eb61e7c0838155014e012405f88c4907f06e414147c3809a047c30d88908ecb1d5c70c411f808e27e402684830766152408f892b0afa37f40638dba8afb000c115897d05a609e43c887350f6a034c3b2836a823f11fc08f440b9cba031c70c403185461314018849081df10bc1248a5d01de0282018c1d9006203ea08fc8f512f204cc3c88737023d04ce23f8982809b04cc528808b0afa013454a8f8c809b100c0458133009a15f43e18a9709060b4c147902112fa102c02080c91b8515f602681330116011c2a48483076637d4802897c8a93100c0238a1c809b04cc0268a5101163c940648ec7008e152478686ff0f2219dc13c45498266022c0268a511e4a06de06489b91d8d04ce2a48133154e032402681b714ee3b0a0dbc13309060a0c0238aa70b1e1b3c54487b706d20e840db839c8a9307040998aa70192013406a89b9090615f44c54133954e20fc4da80c9026626dc76d4133954e20fc4da8483008e0ecc09980c901aa216c5264133800601d40b386f915121ccc3a6813301a20b4c07f8101042e25f41128de10a9235024dcc04704a526d641f8aa7051e032424182770f221cd43da86ff01a20da40238041008a03fc08083a11b92359c1048e26907f2a6c20185e7154e03243e189b9107e0b4c020897d13692aae11586e312f92a9e205828f090609dc2bec57d0b792a6e2f385bc952f120c13b901f16ed20fe02389ba90230a3c47447c3890644ac5bb471d8bce1196156897c88171194528840b01aa1c7471f87578f86216a38eca511eb6179c20187570815119620589b7009a) (ReplayFast.packedGroup 6 0x22c4ce41cf80620e142c285770336067c263896101f62c4c144891b018a022c0e785ab0afe153c2bb86a504f60b4c28a80588d4b1e443c4900f1fc618ac27a80590b62090c2cd81d7042a1a940ee821b0c2227148a2894e8b5706840cd8ca104ee1e4436e8b00839f00c41c28577123625840e785ab0afe03142a7808b162614542cd8b1f00b1073e018838512c206840cf819b0b0a15dc26380fb1236026c2bf848d018a153c0458289162605ac2c48a9d00b20b4c13d878b0f223eec490906907b200cc0e7859b163f1a9421349c5834a2b146654921870a16140d08589033e0f4401a89c5124229446508b01a316314a54ec031070a15dc48d80c5148f15fc28a49f5838e27d4629499f86b611a24c7c4690a9d25862c28577069e066c1a0819f098e0a9c07d492199e2452467e491b8b0a15dc0cd819f098e03da3f0c3bb153905be0098006806305bc01880c503360674240814702920b4c4b042238336067c07a822301ed05be1a4834f050215fc2c2848d006215dc0d0819f0fc2120446289211236324428a805905a609e43c88789201e3f8c22e81a9092a077400c816b02dd246e0d088c5033a26642c4857f153e3074028841916291f86018825d86920d3c140857f0b0a1234240811d833606744cc89fd023a046c8084031869e06840cd819d06920d4c0cf8d0504ba00c414480f5000603140478ca119e22b3c1408c050dba314c2448c2d102a2a7c24dca47197d12260d0819d014a054c449403180620dae6788585069e06840ce83490afe067c244828104ee120c3c88999118a24843da836b06d201441d0801b185a301400480348063067c12e80310336246c07b84951a4216dc2c2834f0d0209dc3c58789105e3f8c3f08d190776167424d85df149a32fa2a7c5770a9d246e12e80311a4216141a7819d069215fc0cf848d05021a0413b87890fe6246c07890ef1a3219c48428927933e0334493491b833a067c48d425d8b0a0d3c0ce83490afe0d040cf8cdb04ba34841538291091a0a0448dcb01123603344c7425d833e068412e808f19e22b3c6028cdb0336124426283bb01f63464144899b222d245e0d0819f001a00cc01a83cd122d28762018a1c963b101450e40318336067c01884c501ed271658e89c519dd2c764e28cf5075a2ffa48bc34f03420d4c0cf81dd0416245c3bb4b1b8342066c217809a946b0d3c1a483530682321c8a88c7c917b06840ce8a34815706840cd88bd01552c5e2bb819b033a15fc0a4814705da144a0e9c34f06a6074a589c5850aee066c0cf835d000a0d7c07a80f70546131a523c21b1f8a017c52380589107010c7e241a78356120c85a836a803b06840cd819f220a1bbc7f190f3034e3124636801d003e059c4414b1189421f7a586c361161716242bf84148d5718bc3554b0583d2079c65c4b038d4a1842559c6db0c2127164e28c0907523422546c4f505a60162397d00f0f9e2a3214cc2990cf10ce62cf872e866b0cd419c83bb156625fa57ec53709192bee2ce85de83bf14ec0ef4af58e62240229cc4e10a720c62579c32901f206222a0c5410d892ad615282a90b6a075a4f3c22b042103ae07589e683e316dc0f84729857a1ca23c1c481156a09da1ffc481035206ac7fa80d30c7e095417c82210f060ffa578c82f1f623eec24f8291214e4522281c4810a052bbe07780068ec71aec3b14aeb8a5e156418c4ae9851e3fca542ca8508bd091e71285051cc108ee123823a95cb2b94573c5010a0a3df2572ceeb09fe3b8a56fcadf1da213fc7644adf8a0a41624bfc01312fd2b6e35b8ecc95b3120c2408f4495af09ac02e822e95ab16948394ad38af2133a504c09914120272568c2770f163eec12844ef89de19fa161c43f08d21104161859d0d090d561aa906894ab010420283f686ab0e0c1aa84749173155c18c4855a0d20dfc27088b88dcb0e9c52a40938dca024a074c5a901d1125e24b8854848b09145bf414386be050a259c5b309651c362d8870c90af16a442b4acf801a2c2a32cc5a90cb1154e2d48552892316cc24844d98dce1362550c009016a00da4d8c5e7223120ce4158aa08e4313d40a746d584861c82175c9b10da9076e4198c9f219e076c19082ea959b185c4a78610847708ec1424a5f94be1ab236ac2430e1a075c36a8270853708c42a44241845620320edc5b504821b9c14d81da959708ac6d74ac9801e13e2563c2d304211a362cf868c866716ac1994ac38b5607ec0ec4ac1816a376a397c1ff001606f20edcc9f0482076c3974aaf82ce0a3c4c84a5b800a436a529cea9018a3bba508c31f0139274607f80fa91c71ef441fcfdb22951ae624f86b88fcf086c52d46c989421f941f683ef0d911f967e183e90fbd193e5b3864e8eb73bd40628eae8eaf19bc2ef429f9d8e0314740424b89c219a20edc29f0496076a371c3a110811a7624f845c8d1b16ac3ab461f8bca1a7228fc41b048616c410c851f03b5150e14989d08a3f0c8417743b38a021f8c3e8913f20f9023e0478439051e0ecc30d80ef139a1bfc0228e5c88170a443f742d78dc6085a047c4390c360b5c1d98fa101de0a44448808f081513562f488048873186c1d98f5b0c360ecc68e86be87fb07943e543b38eb60ecc23f861e876711fc3ad82d707660ff4148914b121e1e443da900f06d60f8c52943fd870a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc54f817b05d602a463e8c1b190e2a7433889ab119e149c027805117e62af45a28acf12590bae018834f06820a942d7835d0ea6413a054c17b04fe16bc00d835d0b0a06842c4819f0152125444285a107b6002c019800703ba012467a869119f902a60bd828f0342067413f8031069e0d04152819b069216242bf8353033e0bac50788a111e6259c26b857d094a41cc3628a13015214b404985eb0b4d15f60ce81a1153e30f401e825285d7067c2c2834f0d0a00c41a082a502f60a3c175816704fe180c33881a1033a2a7c652857d1865180e0d0819d153e30f4657857d807a10e614d87f685d724cc06c8b5882f709fc018834f06820a942c28685003606840cd819f18da337c0bd8ce7052619c434a8933142a2d2c06c839316b105ee018834f06820a942d7835d209e05ec25e85a1087109fe018834f06820a942c286850b5e0d740cd8349033e09fc1758c6d19be1d8c442857d192a059c50286710ea6339a175c34f06a608141a4827f00620d0415285850d0a16bc00d81a103360bac63e8c6b03ca27544588a6100fa2a74532839302f50bae1a7834904fe00c41a082a5003606840cd82eb07260a3c4f98aff00fa22fa2bec0310b0a15dc0cd819d02721d4c26542eb869e0d2413f803106820a940cd825d833e1d8a0bdc62f0cd103ae0188c491886315c4d18c46815b00c40228c42803703ac2d4839d01d60d742d48031069e0d242bf8341092a22142c8859d0d8a006c14482a9097a1984356862d05a613d444e401b86ba03ac2d4857f069222142c886c5092a222c607801b1502097416982ed0b3a167c056817b05d5097636986ac82f716740bd8cd3152e32620bdc57d02f632a412e8d1c8afb167c65f88d3192105ee13c817b0f22462c65040ad806231e46388c6b02f6320200dc88b01d60d742d48c0f0afe0d2444285910d8a167c2ce80310b0a15dc1a7819b033a162434084cb0272105430184f500be11ac8988007015a1ab416988b30036271459188111886319c6408203955215f200dc1a1033a0054037821b003622d4490401b86a60d3c101803117e631b454e8889003522d64d486ff192a2fd4648876b21e522ce0188c99189a26a463846038b0a0d3c075835d0b521a04442859f0afe18b41cd80ad869e0d4c3068603042a1784056906c85d7311462988d3189903ae07585b700620baa44ed00306d5221601885850aee413c58f40eb806206840cf8b25007603ac4428bf317f630244d18bf8910b00c41a7834101d62c941a48353110a22746368c7d18d625c437f805f008601641768c66913b2c941518031069e0d04152801b121200c41a78341054a0a8c2c283490b120d4c44e8cdf0d0a09fc8398a690b7629aa00dc1a1033e006a44ec1a103360a3c53889d7116601f453748858546222c018834f03420d040cf8c4918860a94147801b919222cc00d890681d706840ce8a9f111616242bf80eb08320c6a075c1a1033a2a7c0cf8b25007622d4442889d164e2cac0758cd30c36338a595cbff0c363032075c1e701d52c9e626861b18b5227667a861b1a5103ae59280ea910b06840ce8a9f184e186c61c40eb8342066c0cf80a5113a221406b80ea916b06840cf803b00620d3c1a4835306822fcc6368c7d1836310c59381e711691c5e2418716916b029445a4b2780620d3c1a4835306822fcc63e83af18e12c961a781a106a6067c1058205001600d221cccd319b610e44698b1719292c8e6698c2507ca3252590c5a906ba00c42c285770b3a43bc86d8b1f8286132a538c031069e06840cd8341033e0a3c152890713ae22cc06c801b14e20e4c4644b13851e0b5a582c0410bce2922580c28f0526339a54ec031190e0a446364a2d883e026a4fac1190dfd27662bb857f06be14524e9c1e3035127160d0819d001201aa4cecc3f09fe30b2352cc9d02a630aa151c2a3160a337a111ccd704462fea151c1e303ce330a0b5c7df18a503d680c874b1fa500c601880c705461a940b5819b033e03d4144805f0dfe2762151c031018e0d041a48059133a0bbc3198475054616142bf8492933b00c4063898d833606740a44961833606741a4834100be01640a484750c660bba151c031018e066c0cf82a301e9253e24a85449243311402386fc85470a8c4908031018e0d7c2c28577069e15fc1a082a7098218c423b893b858614620b5c031018e0d3c0cd8341033e05ac51680f4924300c4063835f0336067c07a80070512004437389f72061246e21289d31fae245e2f48d348d4b00c4063854f86be001a111c3ad19bd073e0d0819d0b1215fc18d8a9f083100c601882230b0a0d3c0d0819b033a0d242bf83530682067c2468281039e0a8c6508a9f185e00fc37f815300021e444cc87c104ee120c1448cf101f60e0424a8fb48547066c0ce80c5028e0524169805f0df9073e1118349069e0a042bf8585091a00c40e782a319b6066c0cf86a50a9e031407b80f5092a0a2448b836a8a9f088c01881cf0546336c2bf8585091a0d241a782810d4a32fc1c281a10336067c2a78ca10c5e246c0ee893b0066225c00180f505120daa48dc1a1033606a43b3876b1f62462c4fa46a5997e1a9460242a3931a0a8c2a746a5869e06741a9819f0382078c10184988b57078c4734223839e00c41118005018a022c4c742a38336067c58982a301ea) (ReplayFast.packedGroup 6 0x640cd819f0e910f6e1ed80dd01b623ba1edc0190336067c48580d713b90dae2d490c885d7087c7d6422391163112102c88b13ed044e00e835b0b0a081411182eb022611ac161851e8227088c00e835b160e044a175c2230aee291a111c3490afe1b141a080590d560bba089c01d0b0a0d6c2bb857f1276081400e81130b3a0d3c2d08353041a1624839858f048618440ea857504310816018834f06820a9400e81130b3a161434283490ea623d402f81130b1e00742ce8585069e1a142c8803106820a9433484950b420d4c102858920e600642bb857f0ea6145c25e8223197a335c4d18d08844700640d0819f169a3f0c1d0841f0076184c14d8222822700741ad898f003a18c40894299897a0f4a13fd04701c9095e8088c0482db00742d0811386b6410a055c4ff12810076585801c80ef035c801401d803a02ac0898c27008201dc0b682ed0192016467884f51155084e3f1862a80ef00744458c4d0226309c00c819b033a32640b38077003a044c613840919f102b600c86f90e9a02b2089c01d015600641a781a1033606740cf88bd00de01fc0078009111605b48258bff189a3264058c10102ce23c203fc1a1033a01aa025c4a11f85007600e812d022630744458c450096271465480b1008a01fc2f385af2259044e09680ab069e066c0ce834906a60d040b68139117a044a0b6c19b033a04e458b412d80822c7200ec3e5003902b60b3812d151a02b203bc15312d900760b68019022e02ac0d0819d1116007454f8c1913ee1b3c4d486ff0fa21edc2808791185a0d7c319915b187a16b42cd804904ad0076445816d022e00744fb86fc803b222c0b681a1033a01bc10d801d00ee311c62d81998806069a03bc8bd003202ac018834f068226a427a805900ee0aa4144862f136a125423b850106d500760d0819d00de271410d888b0032066c0cf801d0086059c3778fe30426220c5fc8403020223e200ec031188e316c5f88047080600720b6c0ab03420674169805900be1bbc7f1888b0cee05b460c8c4900de2a7c10d89c5033105b602c805f0dde3f8c00087b70fa215dc2bf81170a2a18cc0d0819d04fe05b445e806f043627144d88213981a331c8798ce282db09fc02c805f0de63ec42bb857f022e14541a48353184a05b4118822f042505b6319801916da26941458c3d1856107c25e89e90b5a1b4c1cb816d0cc509fe00c805900be1bcc7d885770afe045c28a863313b216141a781a1033a2a7c612821904622db44d28c3d1856251425e85ad0da61a143314257936230e20e9c5051351066662390f317e105ee1078098825f128c3ef40ad82ce04ba055c0ad01560b4c08c40ab815602b41a7819b033a0d241a983410dfa017c0208149117a0324089ca51185d01de0d0819d00de044c03b820f03a504de14488e8820b00644088ceb0bd23f540cd819d09ea13fc0a480c919b502ae05680190156334c082811902370b4c40841198aee066c0ce857f00b22d740a341058336067402f8041029222f461340ab848602aa081c5e90ff502ae0d0819b0dba31340228d010bd202b40188577069e15fc1a080ab0b6e216414482a90206144c678805909fe0b4c397918c8207011406484bd131a0e7c27a9036815706840cd86dd189a011468085e9015a15dc2c4843319de10940558cf10192263427a8fd6815715dc2bf845709fe144c05540ad8aee0d242bf834101530bbc28c8058809706840ce804a80ef2c344e24051880a408200cc13700620064638810300a202b460d40518032040c1fd80311116310c02885850342066c0ce857f00de124c089821b015231ac0d589fd0ed601dc37f410380a200c400c8c710b0a15fc2498b0d162902b62068c8080a300c400c848318e1012e586806a803300c400c888b1885006603a80ad00a211e4018804b18f22f842bb81a1033606742c4819f00322fcc5678c750206306c089843318d610947e289fb123e230c4cb86ef20620bdc12b83170fe6066431e41038062066c0ce86ef0dfe1cc43c88ff504f2319c169817a803300c403a80ad009631e40cd819d0032306c2448c670dfe03243c890d104f10066018801700ea02b40288479009631e40d086ef20621bfc3988fe30fe61e44068827902060414169831100b2118c0898c6b035218f444481e900320a6432388c6822706740d08a9e80a300c42c2834f069215fc08c888b188602b4377805120621fcc144811b17e609fc17580a5183600443f0868502261ad436186a10d46151c51a42eb834206740cf8887019a224a13fc03118ea310c2bb819d0b12067c2198425123e03344cb411b8062046444580ad188640c414486ef0fe601442c2834f03420d242bf819f159e43c463a868502261ad436186a1146a253c3334113833a067c0898637124d0466018804b18f2066c0ce899913fa046c16982790f221bfc018896102320324633411b833627f40ce899900622c3c08d8c6702f703240a3411d87420e02054c1a11189012e018857f0b0a115c2468481034206744cc88c5023a319c0bd8c6b015200c40cd819d00be012c02c814918360b4c0018307043623020bdc031090215fc2c28457091a06744cc81a1118a02a40258a9f183502a624086fb08be13d4028d00500b1013e2c2834f0d0a006c1d08031034206741a485890afe0d4c1a0819f054a)) (q (ReplayFast.packedGroup 6 0xbb4064899c809f222c0278031003202a4629805f00fe066c0ce84f502960bb427f8c628153013c01886ff0f2201e403f819b033a006c27a8c77029501e603f803100021f0458b8003003a022c212836e80bf1f7c250801a809f017c027807780fe03244c684f5003600c40cd819d0272246a02fc03100fe03244c684f51fa6408c0cd819d0272068436e814705a60414204805f122e0fe202fc19b034228b2027c07f0192263427a819b033a04e40188c630bd200043e883f70812316a018c88b00fe066c0ce805f0292000c0d080a900ee013c0188577069e16241a98341086628cc1159073019a27941524077809e01fc0cd819d00be0524001814b05a600740188577069e06841a485890afe0d0444580ad00d2086c03b843305da08ac10786c304fa033414482a9156a09ec44b81dd0f1219747f181a515ba01e462340cd80fe066c0ce805f02920d3c1a4827d006215dc0648585009e132412e8018815b222c519404f963601fc0cd819d00be05240648003003a16142bf804f091a1f82027c07f0336067402f834f069202b4519822b04fa052c10785af070a006c027819f003a06845678353041a24a42448904815b017c03f819b033a052400181a1015301a45194077808a010403f81a1033606741768c3f18c605ec034404f833e00740d08acf00fe066c0ce84f5029200640278101033e00740d08acf09ea016403f84ff05da3052027c07f019202a400c401b803601dc02f805905a602b4027827a81530404602404f803601dc02f807f033606740a480c900b20b4c00e80190342067c3c980a9159e013c06c80cd12e9013e02f80ad033600c41a781a10682067c49882a50dba013a056c0190336067c06e80db11f902a603f819b033a01dc02f81490192084c6824077803601dc24a80ad015203ac2408d0481d701fc00c8031069e066c1a48341033e0324239863105021292054c6f90e6602a406840ad8df21ccc054847901a102a600d801901b640c203bc4950152067c00e81a1159e00c41a7834906820a94877828100ed02a600e90ef0b6e067c0d08acf06b600c41a783530682090c42c89290b4222da03dc58f072a0dfa03bc01d069e0d4c10583db12fe1222027c07f033e00740d08acf092a0d3c1a4835321de01dc3fb82810486013c105897f01d501de00e849521de01fc0cf81a1159e00c41a783530682046403b85b704861c3449482a9159a19740b6407780fe125400e835b003200c41a7819b06a60d040cf82a504160f6c2448013000e051447e80dd1261006e03f819b00ee067409c82ed00b2017c00c801d069e06841a4819f0de602a43898acf164216bc00d807b07424134140884b051207744bf81d9054502a63ef8d0480fb12f48b0407b8fbe301203bc5770b1201ec03b843318a20114000884f1a2a17a403f801902320b4c34f88110d8e109c66b407780ee01fc08c82d3003a01fc064898d00be067c0d08acf1fa6408c00c807d182a4134144828f181e33aa03ec19f003a0684567805f00321bfc3c885e907f20fdc20f83fb00fa456c4088c1105322fea03ec05f00320404826828900fa0064147840d189212f435e407d833e00740d08acf00620d3c1a9829907a606cc87a84d116fe083203dc07f00ee032403d8b1b003a0d6c00c8101160e300a03dc07f00ee03244c6805f00322c6c3738cd7051e40d203bc0310b0a15dc05684c9163601dc0cf801d034200c42bb8585015a13242bf851301520d3c0ce807b02d628cc0088a9f060e412c492407b8342067c446819b11fa0074567864100320d3c1a9817302e201f403d894b12320e4c49f86070c1a25444ab903f10c61c242b88a990b7216ec4868953041a19540b64077833e00740d080310aee161405684c9159e15fc289805905a600640cd819d02020334602807712e9033600c8101019a095a056c5770afe144c02c82d3003200c41a7819b033a0d241a0819f129a28f44e380d716aa0a9408080cd1652095c374827c8153006401885850aee0d3c0cd8341033e132c4a68a3d01ae0aa45aa407f803a073c008807f07f6222c10280a90f52316a054c2050152044c55487d1015a344469884250bce4282056c0190152081402186ff0f2202b455487d1044634342f383f70246456a111c019094e1512102c0a9022600646578c9d1952311425385e70a39073e0548113003208140e78caf193a129c7e184250445073e00e8205022600641ba86f31f76222c0e78c3d18be054c05641cf84a20e840e78019015200c408985850aee133c1a7819b06920d040cf8287094b0aa43b14375840a222c1ba44938c6611ba1bac0a9193a1a940568c508153124c1a0803102260d3c1548577069215fc054801d0026067c0d08acf06b60d3c1a985af00362c841ba820d110a076424483da892700741a48341092601641778b2106920d04249805905de067c00e81a1159e00c4089834f05520d4c25290c1003a16841ad858906a606ec10790730b5e2c0c2cd44a58b5e067c00e81a1159e0d3c1a9820d06920d0402c82ef111600c408982a903b2013c0754493868200c4089834f0552067c00e81a1159e0d6c2bb83490afe0d4c28c85150c66124c2d7859b0502168410681d909122984206cb0100310f6e1ed840c89270dac00e43db87b60062244c2a318122fe40f28bfa881b) (ReplayFast.packedGroup 6 0x9e1d681e7004e422a18bc003047716a411d425b85263d2a0bcc28f1db10386336866510721a042af84e500f1008e01185b101c2008a082c5b101c31c34121880d03ae259408282188047008c22b80af15b21f6c82d84a102020a3c07140af95ea1f62011c7db1f7622643f1800109421f6c82d87130116010402380450842108c08080e301c20c5c0bc875f0e161d641d0884b0046096c05747598fb21cc400190690e9311e448047298bca10248cf47238b5e0e72168c28305a1111e223861685a3081c1684709851e0a443ea431986321c247aa84a11eb91c2625184a71e9d1ba61488eb48dcf39bc1488e7a8a97033488440938a96024a36ecf251f16268c7a746bf8b6612f41cb46bd8eba09e232ac6550d4b143c03c46a3833e086229cc0030a720e7221ac04308691a8631884768d3f0bb40b04695880a2502348c5e71d290146020805085cb0eb417242cb816a2822086c2cb02191a362db81d684770eec11d468b86be1bd218ac35f062a001a196c32d0eb11a1624084831d3903ee07d80f9018a063222ac7d30fe618ea139c45504e62b52340c5730b02132233bc59f0b0906be84281e5035e20b2333c3a70e1d1986277867f090a41a232ac47708ea194625c864d890e01e21e4c3c9210903d601f80f48c8b011c282864507f1191e00987e08c8b1b3c3e84643809216441d38427213908ee2ce839d073608ec2ce85388963031c258810b01f1058e1ab8b3b0602058a106c5e9041918de04580068c1f25ec3344299885a0a62305c5e9084a083204ac4490129180e24f860b072100a60ec81bd03ae00a40dd45bba0b6250a2d3c3a705c916261498ad087b7100c1ed44f989f2164c02480068b0b18cc1af91628aff1604410457d807a02944c986f28aef000c2bac5b3097a11dc2b8c473073e2a942ab852f135a01e217ec631097a1dc20b9c2fd02e5151e2ab844300f114e62ad819c8a4f1674006855321e22e241da84e10a6e156c11d80788a3f0eec2d484bd07391476323863c849713ac125451789d610fa28ac6fb08b90b7e16f914a8a2309dc4f5890089af16b44a442658902117c3ec900f1fc620ca08ec4790239025604a826489a319c48c241d1807245341c0402983a200a2267c5b703b1132e1489116894b067c10a4453832627fc3fb4027a302009a214c66f08510f4601c803308a60f4224dc149031e0532244c3af03d206a421eca8b0b8d10a62c8858f098219a2213c49522ca0da218ad1730a22064c1768315029910362c88936880f092487543c5896a0f1205cc0b900d50f8625f805e87b710944f043d38c7a0f263f987d280bf164402f8476867f0e7c55280a881671024059431f8c2e0e7c363865083072e241de91328187121c1e983c90af615bc1c9818308260e0c888800d0b2a18cc3188433049215ec1c9856f0af2133c2198097063e030c308833f0db5025e04b8098849b141455b4183890e0f241e98393083e2dfc2bd85790ade16442ce847507b2031c04580c9099e10cc126827107b63d4c78685e70e4a1ee412487d10316060c560809887b726e47558a2b1d0109c67398ec71dde268c76a424d91760934330827087a70df41bd80030b2211d21e4c46f08e2164488543b18b3a402451d82cd21a643ba1cac5af14ad0416190810486eb0d7c2ac851286e700142b1855b01ed0dbe17f836585d201da1acc86f0c6e21ca192c7190f11063e192818e86af29d4859435580122964185806a86a713fc7ea4029864e00a21a8c60f07050d3e50c9148830701045244097830605f404b8219101e0bba1a4c5af211d0d0e149828f1b010d060f181e705223ce218cce8f1d2e127c748430789fe229a172ca1907190a8e3fe8fbb1f8e0f841c64299885201e214acaf303190a1e24084831e350a1624184811ef109f61e3849084bb0bfc0a642578b6e0f4c552855700f10946045859a83ef072c39d80e483eb07d40fb8076848b0dc40cd839c8477110c1e4837e8473156c1bf84430339088e239878708ed083627f8fd6840b14a479841cf874e0d920d9c045084a040a00cc01908e50686222845113d1006600c835480530064014419f803208ea0cec01910a9066e00c853882f70064575417380321ca20b8c0190d1905b600c86be82d7006432141458032255209cc0190f29049e00c823882470064122411980320d42089c0190c89041600c872281d7006420340dd80320ec206dc01906b1033600c8356815b006417240a98032422203fc019068501e600c831880ef0064142405f8032163c1cf8557154a11cc2fc864c80b317a427f8126809f060463f403182fa2cf400ec0f70582045200dc019018e00341de84bf07320e742c7859500f641a4039843d0886121445c40198b1206740cd81a10aee161400e807f0062006c008806b07f60064064813906e613d400087d107ee245c03f801d033a068400d8011006216242bb858503360064064837309ea00043e8806b07f6179c1fb4019803a06740d0801b002201a401886ff0f2201641a7822b209600640cd819f206209e4345804e80b300740ce81a100360044034822b0935013e169805909ea1f7a00dc29500fe013c01880190342066c0ce801b162e051c03b82d318321b744088c248037013c02f801b00fe032444580791831017e027807f0336067427a814b0292))) (q (q (ReplayFast.packedGroup 6 0x9e44d782d312fa37a2196c095034a0124022810512e63d1204ac0950092022c00280030efe2bbc7a140958092022c0028003012a0a3c48785e715de3dc204ac095018e0124045800500062bbc74d4095812a0124045800500062bbc7b641db85a6044204ac1db01de0e4c196806901290e4e024808b0bce3dc2196c1db0657079486242658bce20143b6804904ca12040d481ab09fe41c40f1821b092a154c3ea8d608517239431541db8092022c0ed80ef1ee1076e2f381db0b7a08fe09580490b22163c4028fe70f26201c11e823f0902243c2b99071051218f4751825b892a159a11fc049018a15cc13b84810c7a3ba4144866f014d08f6024808b1d3603147704237808e0124045858f0b3e29dc78c41db8bce1fd20ecc5e70812174a0d2c049020a38ec0d285e71c9d069604580491c92163c2de8e11018e03147118a951c95062e87e862a830f179c3ca412b8e16167c02480690a4504462c8875c821b3fb413b40df94561c9441687e300923de428180cf07fe27ac46640cf8ed23f6c3b58735090202c654280d2812b01240458e9b018e03147b68ee100db1c943f18a2880d31c2c2cf80490116163c06a812b01920a0c06780691dc201b4144828f1e862b0c0ec906b03b63614086823f1c92061c058406d8092022c7708f7101aa163c0018277176a1dec3c587910436087c0ee905b1bce01b46c280951542197c05a83cf02220d1441340959dc2462c724406d81aa078c0808f4301be076c0b38e4880d31c2c09580cf0192035402485910b1e001403485cb09f60f1c0368095092a12e41c98277176a1e2c10d905b0f4a35840238217136a094c0c58d4b10be35da04ac1a50b1e0e7c024812b0e16033c03483c70b22172c00284fb00da0f0c06a810f0b3e0a0c0648bb50436025415587630ac6062c10b40958b1e1644024812b0e1601a42e5800509f601b40678277078e2ed410d878b034a0e7c064845701aa000c267868d04620c9c04a82a9068a209c11b8dc1086a076c6d3423781aa01242c7821f140610d40ed8e4e834b163c1cf804902561c2c0678069078e16442e5800509f601b406486690cc60cac0d2860d0d19069606a82a5068a0694024877b03c636240248003176a1dec10d821f03c634fc41380950429069602480031e922ed410d821f042a376404a882680db0a241478293099e29fc7a540698e1604ac06480d50092163c1ce839b097a107c0348289052607e48358ee90462076c1458e5080d31c2c09580cf0b1e0e7424a81a5073609dc3c48fe30f16416c0248003176a086c3d28d8913da085469f809500da01a42218a7a834b04ac2c7839d097a1c2c0678049066606940fcc28f04b506962c7839d092a09dc2dd877a819f167c06480490116163c0018f191d8a07e4785828f04ee1e2c3c8905b1f62033c1ce8495097a06940718f211ada03fc5e39168819f1cd41e38d6d0202037c4fa80ce83f301242cf80c91d8a022c78c85910b1e00141998d6d034a0e7427d84cf0512011c81841a58202125425e8f2102770a4c39c412b809204ac385859f02760a3c785808b1e320a4c7908857066635b40d284810506123c3cd412b834a04ec14782890e160124045812b15863d0c2a984950e4e2b6422e412b834a04ec149828f05121c2c024808b025607160828f428257012409581051aed04ae2cf804902563d2c42b8283091e2b643cd412b8e4a1f8c06a80490b22163c267906b047a076c0ee85cd0b9e07e411f81a90d2e0e7403b876b0ed2125419686ff1fb6118413c84f502560b4c10b830b02963ba43068664834b04ec149828f05121c2c024808b0b22163c7b68f451ef6133c83585cd0b9e199430686968277035438580490116163c00187870a223db47bc82770f161e247f181a51b0e2ed40d4821b043e078c5008f45042a085c0ed82370462392c40a843502763b8a0d2c04904ee1e247f1878b1f62416c0458f6d0666154c7a2849501c603fc22781dd034a196c0e245118f0e1c2c024808b12ba14443fd875e8b7707743c585bb089d1fee024808b04ee1e243f9848119362ed431f849504361adc2a981931ee91446024878712ba144413b87910f121cd43f98481176a240431f821b0d6e1f560c98d8c8a23362424085108ebf1d7c7b847878e16167c0248f1b0f0e35b414385108f2b163c54a47878092167c0458f190ebf04f42a947598df21ccc480470b8092000c002808b1ede2bbc72681051e8e01143858ee5018a1c4e1298e9e8e1701243898f77000600140458f6f15de39340828f47008a1c2c16e87591f051d7652186d314be05823acd031070e0a24148849508823e02389c049000600140458f6f15de39340828f47008a1c2c16982190462163c06483e11dca3a7c14784350de51c2e024808b1ede09e43c880ef0ec23932375c4ff10011a4e52888908a5f156c37541218d26048436042578a5e26b412b46e7856e43da31bc1e90351074600681d0848b163c12242c386b60b0a302c6050dcd0f6e02283da89f3003c27c457389020b7a1a9c5e906a500c60628030809f15cc027460581aa18120b5c54d02d50c76023831c8aef164c31b41f1801607c2128c00504a1157e2d7912681d3167c07440eb818e03aa2aec42f22ad151e318857689cb14c42a343e1818e0f82211c76b10651086334855d0cc9) (ReplayFast.packedGroup 6 0x3ec49c8e85008e031c2f38f2f0a0212041d9818b13821d4420f874681f701a403a806d00ca168408285e701f620242ff84810ae61744487898b032a216a07dc0750bce0414032855f00d201b42d0858f01f604a47418e7d01be23fc4878fdf1d160a4416980cd02c23a22094c0750bce041403680650b3a16840638f0f121e0a2414880cf1e6503ee0c3807481bf0ee4256839c80d301d403680650b3a168404580691e4e037c79281051e1a0a3c2b98481121e326c7958ae90bca1254337843f1e5903be2c8858f0902243c2b590fe81bf01b403285a1011601a406f81051e19037e036808b00d201942d081b680d303bc03a85e701f6032403680650b42041403485bd1d8501a607d80750bce163c06a80c900d201942d0828300da16742c881a5092a11ac25e88ff03220ab409480df0d61064679d81911e81069602380fb0b1e0354064806900ca1684141839d15060ee408786bb206103ee036810501f601d403285e70902204c2de84810dbe168478a8f17121e0656144806281f701d403680650b422a6c787407580ca1684036808b1e5201d40778e3480eb019403685a101f601d44958481138101d607d811700ea019403685a101163ca42c780d502ce01a40e28f31050606541ce8a83077235cc087810111e1065603285a1050601b40458f29009212742ce8195095a3cf433f81a4838b22b407dc07500ca01b42d0808b1e52012424e858f000627c42ea885d0192120414186e7106a3cf407d81c51ae61d643cd803d06ee123429d843b14490716032806d0b42022c794858f10ba17545418495020a288464d41a58ce22812086ca83092a04320bbc0471c4104ae2f48fc6821b120487f80ff0fb20774398892f0fd503fe0d48cd921fd03ee1dc8836812b139c104406d80da070404a40e38ce2128c149864f210d01b604a806d02ee01b415c8094819f16442c784c51486029c05f866d066e1b5c07d406d812a2914032859d0b42022c2c7806d14a6065c24082830e4e43fc24a839d15060dc410380cf14ce03140f18d64819f01942d0859d00da0a0c0cb84810116294c2c782071ab6078c0d48a670ed60dc4807820d073901b603680650b3a168404580e31dde032406786dc81c70de43c5905b051e0354032858f021a03fc0718495073a2a0c1dc810e821b01942ce828f000a000c129877b03ba078c3f58aef008a353a067c3790f121fcc7f187910e6a0a3c2408783176a27b457486df01a618fc10e81ed0a5a2142036c12b00da02544d181e5021a0a2414885910b1e12040d4876b0ed2403c40380cf21fe18f412d84aa80db04ac032859d1ec206940368436834b01942ce808b1f22163c1478c9b0f0612540808a831b2904ae032859d012a285c7cd80c9018e3bfc4dc8eb8812b041404a40df861e1502058c28911ed025603285a10b3a022c04a8f531ea21c9c392882d01623d3c06480c704e23a3c06f8f55052645445da85ef0b05037e04580650e4a20b47a9859d1ea21c9c0588f4f01be11e4095863b0cde069447f8f56834b01942ce80030da610fc23586ab0c5a14f42bd80c306a104ae063808b1ea6164435a86b71eae1b4c35586ad08d60ba421f89e30881037e032859d01163d447a990850c7e18f47aa86b50d6e19bc7ab843f08d61aaa058c4810c5613d4842863f1eaa1ad435b86ab1ead025603285a1050616745158f61012a3d6c24080b11ece037c0628e950256062624a872721fd04ae2c78a83073a35fc1dc83710f35037e032859d1ec2163c76d81950a022a0c14581e91afd02c624086df210a3a54415882d018a1cd4807879301623b6a04ac0650b3a3d842c780c9018e3b6c74a804711d635fc1de8a830aba125425e8e430f4226d2034c66b0f8e0622032c065018e01a40248457092e02540d28393130101a603280c9009201a406f81051da6268c54d89f081bf02540d2804304a602540d280430dfa04ac032804905ba037c04a81a5008640c2095c0490116071206fc10505123d3454081f880cb0124032870b0b3e04ac78d81db01be125a0edc06500d104ae032812b0e1601240ed849d0bce08da0edc0df02570194095804900d204140ed870b02e6099411e420d892a43fa0edce8d018a3b4a0b9cee7018a3a82032c105009201940b98f0b012a2a1c0d2417380ca012404581731e3202540d289a312e6010c11e417380ca0cb40b98095034a01240228973031f15cc7904173812a0694032832d009205cc0228973031e045c1298522831f02540d280450092163c0ca839f083e08347918481146204420b9c4f5012a0694032832d0092011428084ff02e625cc291417380ca012406a89a301961a7c791406583b60cb40828095034a01240458f431e9201142f384351da60314746848f15b2103c3ac8f4b1aee290c259806509ea13fc7a6806302c20a241598675031e326c0b9878c80cb01240458f430bce02540d280450b1e1cbc032879110561adc13b863d1e9a0a2451c4435809204140458f43030e0cb20edc1db012a069411fc04504a5076e0d1832d03b608fc0d18049072603142f389f08727179c7504063890211043a984950cde018c87f41db865a0124045850103b63dc42f38ab883b7140408b8795030e17a47c384810ae640440ed8f84865b04140248f45065a3c6c7bc85e7100a16343c985bd092e)) (q (ReplayFast.packedGroup 6 0xeb46ae86ff0ec200340208e1f0aee36f412c81f6839f16343da8fe7201611f422f81cf07ba169a1f3c07905320f048ab43d58bce3f9a1e5c00d20d20e841c787bd20160d6c1e584691d9d0f2e5628ec885e33b148788ecb05e23b3c148849505590bc6762800d092a12bc25d83cb20d20bc41d08dbd00822d321e5cec5001a15da1dcc1e7092a130425e8e6d1d8e0a3c1d68776876f16b4369843f09d61d5201ac4ed09d200d21cbc4bf018e11c2138cddf04e2378a16cc2d9006903ce079838b8716198a0c0c18101350a5681281c881ef0a5407b425b8ac2096a1bec3fb08f20fdc82288fa86ef12fc063801c821f045408782c10725088e2438376841710b484d418384c6082a054c2dd04f101ee22280a8806f03f40068b8903060ef401b807b0b220124224822306f9017e024805e8727031c6344381800601241bf43778b6618c419f86628447121c328854b0caa088c1cb40fd890a0ee415d85f906f5007600e80fc86e31684564436d8b4217f21b3c0c906a2112c1b683b90d4a11c21aac6310b66110c04f846f00920db429c43518a6214dc23843379f622db2196c4e10c990c4610b865704290c3e024846c85e3004418782f120d10c3e243841285ef15ec2c082f685f32b2420c42f7891a0edc1bd844321ed0bc61e580788577000c0249068855b1fa413b4271855a09c2159d071217e0d3a150c48111b643fa138c2bb0ce219042dc82a100060acc6da82ab0526038c6ee866104e22c22159c0c7018a37746df848111b628a2150cdcd05420aca16dc35b160d0ace1ad82b2857737341ad8049005e179c159c8050eda18dc5838d3c85631adc22a42ad84e225fc0ee82a10792047426842a18bce3782138cde10506179c3e987f322a2421435a86b708f237941388dd907022dfc2258a8f0902377431982ad0d6109c62f387d30fe6120c842408b8fa2022a070c38b01c1095e2da809f097a095c2394265a04e1e9212dc65d122509563d88366847b167c564423788d237ba110c3bb0ab907ee05a835483ef41a457e837e83db210485f899483d70f8425f908f0286088a0f0c49f1051076e2e588ca83af3d3427f8f44838b011c0228da2817701dc09380bb141106e63b08774836f01242c887bf0f6a109c1c74107808e04aa07fc7b70f821b92053c425008a0b52017c1c51a8203fc6f0802f03ae029c512402f838a350407f8de103720b4c0f1877b03520a3c3b3802f1f6237b42ce8e03126a469207fc1c1020e1f5c07f86fe820f070408381b6838b06e416981e1038a076c6f08ac3051207aa0edc1e1038a076c0dc82d3051e07ae4308bb483c301242c98007043a00342d141db8092164c583822103b636ec2c785b9038a07ec56189150512381413b87891fc607b20edc0490b2637840178b071bd906e613c87891fc601242c981b9144a37b42ce81a91c0607a45838d40837309e43c48fe30f2201242c986ff01fe06e40eb81eb000d041e0228a2503ae375410e8d41075e076a07fc045036d00be0fb8dfd08fa06e470181d70b22163c083802f1a82154c6fa80ff093e38140f08791105618f4337918f0cd1078623e85f2805f07dc6fe847d0372075c2c781e3046e00bc6fa410783ee37f40dc81d7092a03fe23e8b3501fe269c5c981e103c61f643988fe30fe6034c06881ab22a614ac17b84dd020e1d0442985d10d8107de6dd81f7047a35040dc81d70fde0d84024859105120a442588e0509821dc211ec1b903ae01242c8823708f211cc2c384950d32381211bc1b90d12075a110c5a3043b002c0248c2283b71bc438741b98b260d842dc85a3014e350400581b18092001a0d2c04903b5029e024859103ce0ebc05387750ede1efc3da87f105b62f6c2e384791bfa19c423986431c0a12f46fa40a786c216e42d180a70372445c1448a7303ce005c8b5828f1c0a36ec06781a51be9029e88b828903ce16e4024916b051e38146dd81b111360cdc05341b194e60ebc0f3801706c216e42d18df507aa298c0d881a5843a1efc3da8643034908761188791158e09e2106c0471b9107de6dd83e11be907b60f6859d1bda120c0d5821b0352095410b821505a608c413c86bd0f221e2417c87350f6a1fcc11080d106d22fdc31e87810576007c55f41eb83da16746f684830356086c0d482550346005410b8215002e0b4c11882790d7a1e2c3c8878905f23ec439a87b50fe6088406883690c7a1e143c082bb09ba1d1441d8779020e19e45b681ea83eb127c240851483db07b40eb87891fc606ac10d87910dfe01140fa821483db09e416981ed0ed61bfc10c804503eb09246d541ed83ae09dc13c8311186a30c40d581a904aa0bc415883e683b712f402f41d79c0607162cf8dd4836f37843bf8dac834b35046fe83a917b506560248686832311641f9418b808a01242c8854522ce4082094c76b0eea19ca07dc0490b2203c67e980012046022e3db89b0810f0044208837c810b0d7483c40839cd210947cb408189c6132203ac1f503ad01b603681f701ca192434d80850df101b603687c10722021c0418fc880db1c140008081039501a62ce82670b020b0a032c2910b150126034806d00ca16742d0808b00920a7c7938e81018e3c942818f2d020a3c342b98f2b00c60a2407882a1139a05ac4d78dd0809301a403a806d00ca16742d080490b1e) (q (ReplayFast.packedGroup 6 0x389203dc379021a007c31884bd0a8e13ac276804901be0e741cf875500f6121c551846e89db12f4318809f08e61214258917c89d7007c086837906ab12f431880df073a2a941cf8755019a0d54061807a89d30edc23944e186b63b24268c631034a166a258c5590ea911f6024904e88ab422c6ae437da1e20df4548437986f2043400f845508fa12462f484ff157111f62818fdf0b1a0b4c3b087b91c51109e22b8ed115be2bb21bcc10d003e115423e84271dfa17a43e98fe71fc63f6c1bc8e750b3a06a438181dd1ac600e61e6803888fb109c76444558b3a0d6c82743cf8b3a0d6c86d410d821a0f3c22b845515ca2bb47754455821a0f3c544852a887f11f48084429808a182a1e7c10d003e0f3c77585e91dc618c41af8ee7100a1e4c821827705120a3c35b8455085239c21e7c10d0a060f3c248843f1d9112461e7810d003e124430d86310a063bfc15187fd1de23ec426e89471cf10f3e1e784b11d910f3e086801f092226241e744ab86f2355a1e7c6310a061f4c7f38fe31fb613ac26080c709d206a44e98dc903ba359c00483ce8923186c766443f86563bda086c10d09c212ac5158ee6853b25bc4b887e3100a29b437f41db898a1244067843f053a076a255ca5102190a8673b89851ac904360868ec914563be20dbc4c50922172c21f410d803e04341508143145601241af8ee71de206dc6b384ab008212ee863802e8957094c8188e79092f0a2422cc4c1088106de1d481b713a50a8600f81a5028504363178ec51d9a179c0a18049034a1f4c2c68fcd0f9e13b200fc4971dba12ac76b801f021a3b5476c849f0541043624b845909563b5c76184bb021a357a25dc497003e3b647618edb0bce12ec40244ab892e3b7400f8ec308b20d6c2558edf09aa1e4c2688d5f001a421c8178e6e89a33b6476f84d509771db431b44ab9dba3b64761835b0c663b6c2f384ab1daa12ec6af800d04a2001a25dc1e9075a1342255c6331db63b7426e879d1cdd007e24b8edd08b2007c6af852721e23b5423c84ab1dae171c36644ab892e116400f8d5f21e211e41e68ec309763b7c2f483d309aa19bc3b68a4d15f5007e24b8459003e3b5c76e84ab1daa14442e3c5e71db5144624086cc89570eec761855d150e388200fc4971d86116476e84bb1dbe17a42558ed5003e39bc0638fc700822be46df44ab892e116425d8edf0bd20eec41284aa897712ec22c449788b2125c2888f091d9e17a42e3832b1e01171e2dc8f090bd21c0c6b490f108f20f4c402890f056a1cdc06884df89be1c22288c4970a2116ee77a8f030522127c57881e5052a1f6c4f787fc8b6b17a437545a79f6245aa2c5c35b000d0ae615c8e768b1307743ab4567852215860f38af6892f125c2b085671e02079478285778bce43122b3c5610ace125a2b8ceff1b8e05062f381408473003454183bd04720e6a2b3c3fd0987130c77f4561892e11642ce856109763bec78285e70ace3bcc1ea880520161db43818d69079a43c423c89951cf6293401c456b95f2372a2b3c5271ad216ac020823b0022372a2b0c459092e15842b5856721e211e426186b91de115ae2938567886a130c6b345618976130c77c45418fb627ba24bc4971d9d12ee2ce814288b312ec22c8ed31dd2273c775452d8a5a0e7229ec4d50e0a17a43e98fe30ce514de2a9852d892a2b82295c71b1e0d12ee22c84bb0a563c22151c3a70546302a295c5e90b063b3a25dc4bb08b2144607685038bd2179c78344ed9d9a0d7c2768dbd008226c227dc0c7055513b67638ecd0806431c43d8d5c89d70de473c44e9880a46748b7881c89773b0c4c48eda8963262477c445988b23ba478289891d9d116622c84bb1da63b5427484b11dad13a61af86331db6179c20187d30b1a3f343e7887b1abe09444d890c712f1138e7628ecb06263b1a0bac17507211386762871b1d9906de0db876a8977102c24bc4c31d99116624b84bb09c23b3c76e8ee91e02079422c44e189c23b64769847d1222248c41544e18f863b941fe8ec48977125c25d8ecf1dba3bec780863309ba268c73d44dd897e01cc06385708977125c25d8ee51d8a0ff476944bb892e12ec205861b1db512ee76485a30285125e24b84bb1dd211f42f18f04897712ec76984cf9dce130e41f83d48977125c3e184b18e363b6a24bc4971df603ac78285e7095718144874497892e3b4c77180eb1dce39c425583d4892f12c430d8edb092e1fba258cecd1d863b242f380eb1fce39b4255cfdb052e09da24bcedb1df20a5c0758e78891b0a4457b446d875a0d3a235c00d0567127c159445988fa248c30e41f78902240a0cec00d0b660ef40ce4039801a00e408581f6804f1284013419d873a1b9c261819c889f0e848a4411d91c60472224c49f075a1aa4845411d8d7204748a4444389460a5c3d2873b22d10e3e337838e886b078c3e543cf8c62031c3508435079e1dc221dc59f218510de3d688dc803f0a4c25390870b121dec3c5801f0c4110d61af803920de1dc2013c101004d109e3188896871f3eec7d8838f127a0722187c35f061d104e23c82de84af18c412b425988f213d41cb41cf839e17a42f38ed1103e3b144f8899e839f3f9c80590ff0b1a1ed422b84a11cda199c55c8ec515be09640e78ec506b61ff47dd838d069e0e3c20f8ecf092a01a423442598742) (ReplayFast.packedGroup 6 0x179c2298e62858714ac5438199148a07a41c7859d06b60fbc18a82c287df0fbc14888050e0a25aa1f7c5e7062a39721c7ca4503d20d6c2ce838f083a0e8c86d83ef0e06354a20ec5e721b6399a1f7c35b0772386a1c7c59d023e0fb424f82911ff61ff47f38b9705a610741c743ed87de0fb4816452b8a5629140f4853308a629140f4819305da2a1c1868e648a67291429181e88a5706645438a4503d2148c1e785a9077616741ad87f7209e0ec4303839a879f0f3c72c45238a4620fc3b94523852225aa28cc7f703260c54118821b2332396a0ccca87033228ac7274199948a07a45288193062a086c0cc8e5c8a2f06dc86d451182ca1c82286c13303550d8e74d84c11ee5064621280450c02000405385450fa20d8c0c845078c121aca27dc35b07710c3631786d3061a1382276ca1903c113ae0248a5c821716bc11c40738c6601cc25f850d02161dc21b5c63306d50bf631984bd05fa145c23944478da616b422384d689d316bc10342c3a1b6397a034c35b08d20b0c2bf806889c7067c37b807689c31b4c317816109871ab429986c4896b0b4c55744b187f643ea257c5af152912ae2f38a94855f0abc2c6448d8b4e1bca23ec22700ed0dee2ce837a887f0b4c21f445b86ba431a1ccc5010df20004882900b0fa20e8423083f3083e12541cc44559d023c6438b8d6e889f11a47904449851e26d2036c4a1051e01b221eca510a45109e1488602879711a46e543b9818a2c1a1c4c47f0fd90de62348f2a806b02d401a434f892a05aa0c6c33d03190a5634e90bf229104362d6810c821712d408580f6817702ec09386f6823f1bfc08f423382f20bc407281e9052a17a411983850b2e3b247658adf084e138c24f858d069e403c1d083ad08b6357423c800d0576001a14ac233070a3b4477e85ad0b763c22119c29506f217a41c481e5091a08ca1c4c5af1ddd0de62d78ef4853b16b41c442338b5a16bc77941e982f207a411983b906f20f2c14e85ad0b623b7439287e315890a76240829c8797294476285ad0b623b3c761849f15e20a443c587db1fd21a741698479083a0aec3de844e86f305e407282331d9211541bc43b986060a540f285af08790c4e2d78ee0852b16bc76341e981ca0bc40bc859704660f2c14a830306f216b42d88edd03d20ee41898ed283d307a422443798b623b5a14ac23302f20bc407283cb06f211f419585ad03ca0a542f38f04893301046e54295893e2bc41488541052911f607282f102f208cc1e5845583ca16b43e58efa86f308cc0bc82f101ca0f2c0f28379087b16b43e58ef28797163c76485ad0b6216bc7678ec31d8e138c24f8af105221e2c3ed8fe90d3a0b4c23c841d07961ef422a44278b5a3b3a20ec595201620621c4c5b11db90de62d7817881cb0bc40bc858f01ca08cc07f83790b5a16c41818ed31dba0a0c33883891abe0034330841d018e13ec3028b08883b00342cb800687732c1c6af43898c6e07a41d6843c86f316c41818a271db503fe0bc85ad046605e417880e501fe07943e58ee9134625cc73d8041018e15aa07fc17905e208cc07285af01fe07943bd40ff83ca0a4477982a303521db407f423382f20bc411982ad8b623b62119c17905e216b42618f0081cb0de42d68ecb0b5e3b1c2ca84571d9e0a441568809139a129c3df873d046620a4072841f1c3e059444f42ad85220ab48b382de86f316c476143038b6216bc76a42f18b4a05e215cc0411b810abe3df87cf055d0576022842502b90aa6149904c8543440c2c6425789462b82103c63309b901d61718074839f101489641c9808a04aa0cdc7610e5905e6082807a82bb3f0c8898fd681b70e9c3e240cf86be11f412b40cd8bce210a058c0b10e1902fe022903080bf0e2407586330286012402f84b9083a090c38680db019a2594154819b06461ac2033cb7700ce18fa03dc01f1d8628ac76d401f80f6007c1bc80cf0a060cac05f40cf80f6007c21340bf89223c0a00fc07b003e033c05f815d03ca0cac2f38ef1021a1d9c0d4410d9f623eec36981c9038e0a241188441140e185a05fc0cf021a007c1bc835b1d963bbc77f85e7017e18bc827870304a21a1c6b240cf821a007c1bc835b019e05e423481db040e0d6c23480491fce3f6c3818b07095505e61ad80cf1d9a179c3fe8fb1209e021c6ae911703b6073a067ceff0bce243c14481791cee033c82741cf851e39b20aec1cf1d8d02fe2b88eca810f0034024858a80f70de403d8ec91dee07942bb8ef880f701ec1bc810d003e021c28182b9017e0a84178850302b90a8615082da85e318c42c384c1018e0ee205fcec71da21f4c3f980bf0c620d8456d82f108f218fa178c2f108e50ae628182b906061264063815c893318c4281815d0b0e13041dcc487090a11dc258851886071c0c6b242b98c623b2c7638d5d03ce0ee41d687fd15ee1fe4144860e810f007c086835b010e11f416d42a1832e05e448742078bce268c73c415d83ca0ae2043c10d003e0de41ad820708fa021a05fc5bd1011021e31880bf09c20a84043848702ba0eda15cc7d315ee3f8c14782b882bb04d40b083030d55021e0f2863108e611d42578507019a0684043828311aa057424c44e18c62161c26083b6817f18c47658d5d077213a203dc379021a007c270807b1dee268c73a84c51506358c2d58045017e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c4758d8281f703ac037805f100a1db44218e3b1c56006c31b8d4881d701bc02f801501d6031c25f835d0bd23c5c72385af0e46082c02284ef0ce223ac6c190c7078a0f9c6f283510506101458c40eb80de1f4c42185c11c5503a602280c38b1a1f3c3da85af097e0e7484783a1083e0da412c83f880bf03a402f80c281d33a640e48e0e81873dac0e48e4480bf0a4c02f80bf1c8d017e14989b6802b005402f85a903e5017e00a859f0b52050c00a805f0186033c00088170fa203a42f380fb1d1a147c07540fb8b3e16a4412908f0776107c5828ac91bb103ae74c8e8d07760c6c1fd80790c321eea074c5a91d2a209484780e90776107c76984a91e99030e00a805f019e030a074c5a9211e107c32c807b108a0ddc0b28d7f1c8615f46f040cf808201146d28e0f108a05da061c5a914fa00043e8805f002a16a40618e951ed23b6c847841f0951030e721807b0b523a546bf908f0cb2211420f83771bc205942be40939e9a38ec0618ed2811701140bb405f802a167c045815f00bd01ee074807a81170104022898680f70d74048405f9ed2390c02f80c31db5017e7218761008a17a406a80931ece0a4c80a4015802a01ec2d480cf00bd01ee00a836b0b5203ac18a807b008e050c02480fb05fa022a07dce8d01f63a52045c0150b52050c024804706d618cc0ed8f4b1ece022c72241db808e1bb2090c521024106de0db81da861716cc1aa42b58c5e0eda0f5c0c703d50aa60248538853310f4404424d890a19420b9c69302e5083e3188574838b01040e241d3888a14ba0ccc5e9063904361858ad681cf068c0cc40dd8b5e0c7a060c2b509bd01be0b680151e222a1c7204015820a005429385a90776209428f80c121de12540378e471d32360c7b580450551030628f80798b520ec2037c5e90b520eec41283170c4e43bc25684b9065a037403c837b151e14fc24d90f501ca107c3224015820a00547238e3b1c86019e2418066802b039c25f85a9073e107c082801501ca01bc7a686e11ed101be022824c802b011425f80c70cb216a41cf829906a213743188553154a0d7c2848397003a11e429d832f03a617a400a40678d6e019a00ac007029a0054169854d018201bc10d820f0c2218644608f0b1e26100c4e540e7820a0d7c0868e3b06ce18c482180e71c86369402080fa86cf04147238e0f1c8a421c3c487f30e0104360828045021a074e4fc8f16821b01142f4810d0126039428284bd0bd216a43d14093897a032435084f50a1e024c81b86be821b04140228a871cfa1bb478a4093877e0f0c04940c385ba074a045caa9011501fe25f801b01be0d9c1bb856300fd024e03c80c90a1211c429d849a80ff01fc28480c280b7066402d8f33012600ac1bc405b8332024c1ae8469005638c402285b903b63a0c2a4881104620b4c3fb8110805716bc1ae8aef085e15741248613013a0854228802b00b62ac2049c19901263c6c792810d0f7238c41ed8f30821b0bb40f4804701b5024e0cc8f250332024c7998291021a0de671882d5808a047a086c02503321ee416d82ed1ae207a488b80471f7d024e01281991e62179c3fe810d03ce0b6c6b840278bce148a012c025004e10e404982d514a20124002819908d2063a16ac0490215024e21c8a51009200140cc82d506f20ffc379809315e2113a1ffc045008e383406281e88127012400281990de62bc404980c503d2234423c82bb0742029c2348e3686f3012400281991c5e1d843ba879100ca0de216ac43908aa0ffc5288049000a06643798af1089e3f4c3a58199012603140f4850111a211e416a445583320a7c0238501009200140cc8379052209243dc82d31fd226443c881650e9e026480c80b51ba110e60cc8809008e1bfc3ba8791009200140cc846900ca3cca013c0250092066406a80cb08f629441e7802708aa10e40228e2d033a43e43fb8e3708f208c43254455833211547174035800600d223dc0d5019606640138e3108ab011421c409380920014049402781aa28fc0654025804a06646b88049000a15cc2348d74804b06640128027099610f414388d0804f079c0cc80d50e2e3c6c22180271e4213ac22a402583ce14ac265802503d203140248005033215cc049c4691d11009602480030a02011c46883870a321bfc377800108f211ec26985e710161c443e882bb07060e841fd80250b8a024c1f944cb809200140cc8809008e1bfc3ba84cb08d23cca295c1e7051e445c3ba87150e6a212c1d0874905751306260858701f211e4497431581920c52291d00d21d23f521ffc04707fd14662e990e911a1114e00480b51005108e17681e8883b14040f442d585760e8416a841f0e8500d601a88a287ff28fc0f443ef890243fc3ec900f0e623f8c3f9842307fd0d5e57c83570a76058a1e7c6c9074509f66f38db704fa37ba1dcc15f1ef10e3e52281e8858716a4161419983320cde12487b914960852161c3bb0399066652281e903322a1c16180c5066e0a3c13b87890fce064a19bc4531c2d0b0e5438a4503d2066406280c9009200141618e15051e1fdc86d82311cbe266c5b642c3833229445438a4503d20314024800500060b0c11d838f0a460f3a161ce11051e1fdc13b90db04621e2c19b8e50833329140f48199150e14ac161851907de114c1ad83a30e06385c1dc8d4e87df) (ReplayFast.packedGroup 6 0x20c445487dd20460fcc1998177011e101452290c71ba9063601b83b5083e011c00a818d039f081478d4183880a0e6201bc18314a200da0d8c6951bc1069620286ca806f16bc01b84ab1e3d00de280801501ce00dc7a38f4b15b2237a0c1c183008e00540c68f2f002a016c78785b714fa3cc20c6c18301ce0054047835d006e431c1f28ddc830700540ad80371e3505de0ad88a9148a3c7a0adcf4501ce3c6a0a6cf891f060ff47914143a29e1e6208ac0470571044e3678ed2821f056c0a640158056005207ec04102bd03ee31280f780922b22074c041039d037e4028705052e45a42c48b9681bb25bc26a40c3808e1262007c00f0f3d02fe0208dce81633b4c53e8eda813f079c2fb407d880a2e6452a407985ba1e3a02fc21d03e1007e0d88ac88037059c16e85051321005600d80470082027c02f801f002a02c405f8e0b00fa01e205fc01b003e12fc1f0916115920712058c01b008e010404f805f003e00540e080b10b6618c426e8da11c160324115845b017e147c06e836c817f02c425e86310036011c02f809f0b66137470580c908e611e470c8e1d0bd2176c70840b18036010404f805f003e00541ae8079018e001c0078db1002a017c00d8041003e0d740638007001e273c6d740799c3636841158310803716bc04f805f003618c426e815f1c31006e2d7809f00be007c00d8143040e1684058401b80be175c04f801f002a02fc2d785a1002601e411c80c30b5e12fc105801a8187386c70b85671a8902fe02f85d70b5e027c058858d0f9e017c00f83e10692030c564841f1c9e2c146d340b19c2229f470c409f803e02c404f80be81bb2d5c8af9140817f005402f85d70b7902c605f801f002a017c05885e7062a26e471340bf80be175c02f801f002a02c64028fc700820a3c3578acb05ad017e02f80b1003e027e319835d0876027a058c05f0b5e081c02280151086179c16a82531d79017e2d7801f01be18c405f84dd0162011402f80dd0ec203a202fc5af0c62137425e820f06c202c430d8173073e3afc20f805e81d7179c2f48f8681bf037c00a40e99d4a276c75040df8ec21e443ba884300ca033a06ec51f01f902fe11f801480ff057c71a401f803e16bc00a80e700fe050c05f81a51c6d02fe18a80ff008e047a03fc015003e039c02285af040e01fc0af8e8680ff011418a80ff00fe16bc0a18049221213d44d482d30536086203fc495089101be2f385e91e7d007e2d7835d09a201bc00f801500fe175c05f84bf104a082c1d0801b0b1a1ed40768e67107a394205fce171c36386470e8671056101fe03780151086179c2f480cf1f4e0ff479f401ba11e209406384bf0036037c03f80f7021e063408a40b18bce17a475f406f86ba01bc00f801501620a4406e80bf1c6d037600a80b10522210c067c5e70bd23eaa058c0b10bae243a05fce1b1cce12fc412855321de0e846a98e51107a42d44e940b1803e005442185e70bd23afc79f84bf0aa6024e2fa8d9c803f03a400a828f017e02c400a801f012638dc4d18e64817f005414780be803f00540e0835d0126175c40287fd0e0a1b3c4178b6d003e08c406490c7042a03744078219045e10b4173826d1565024e0228fc70ec2179c2f487750126251c7d340bf816200541ae8553061e431c06780bf1c6e399c6d7821f1769033e1ae90c70aa612541da83c7047e175c5cb8af70cde07742f0862901d502c600a80b1047e033a058c0b104a503ae303880f11c101e603c87e121de189c12640cf9aa6261471b40b1808a175c076409382be3cfa02fc50509520b743e68fdb07ae159201bc0b10da900560b6801500be03ea00ac0cf0a8e16cc02f8e470bd200dc00a80931c76168411c80fd0082369411588d9060a2d5a067c05f1c8e00dc2f48015012638ec2d08e4509aa3f1c3c98041019e05dc8ad8da501920b4c1b689e711b2116c0c14093802a39042c68fc70f6a01040bb8da50192116c72191431a91017e02f8093002a027e1ae84bd0c6211a415a804908e5024e02f811301d6011400087d10ec200dc00a80fd0c6216cc26e8e8d1e9a03ac426835d0126032404f84f503b60fdc30f89c9229d03f631884bd0b6603f427a846f135a121c19f875481fb00043e884bd1fae0fdc20f83fb0d7e2dfc07e83350445076e7a485a12085044e02f804500021edc25e85b30906188a02fc05f008a1d840af87910b5e081c74a90871ecd017e022800102be13547b4403780be00dc00a81130eca0c2c785411380be00dc03e838e806f017c01b80fb81f6000446b8e4281f70c540bb4037806e01147e380738bce3c4a01bc01500be01cc07d804503b63d2c4758d81077a239c0ee85af22ae00dc1ce830f01be139408941db808a18cc3b080010f2220ac46b827904ee421c842915105a611e435a86ad1d2a0a248b9895b072503ee7b1804501f501ce02f801503b638ac7208e4506c219c42448d4903d601cc70741eba10e17043c441db80be076c0f54073897e031c8b0807283d73c5431987610f2216bc18a81eb210e39f20edc1db008a170437741db80be00547b18045002a03ee37684e91d25017e074805e81d7179c2f48f6881d30d74037c20f00921bd202fc06f00be03ac7b58f151c8a01140748f4b11d6006c6c040e99c8a17a407440eb80be01bc07580fb0bd23c5c7238f4d008a)) (q (ReplayFast.packedGroup 6 0xa3c13b879311ae3dfa08cc35d09fa1c4c2a983b5092a040e20f810302e503a6259801506ba3ddc2a983c7098a3a7412980450082392c08c8de881bf006c01b80df0bd203a4791879712d21d8472940df803600dc06f815b030603b47c487291bdd060e7e380411bd905ce1298ea482b700545178de881bf016405f8015003600dc1ae84fd032a037c0e08079121d037e7f38fdb01be452c7c040df9fce402c2d48553078e14dc24a8f8901be3a9205fc01b006e02fc2f48f230056394c0a6c04512e502fe05f801506563c8c14385d081d317a40a640bf802a3c6c06e8f7c80f7345c570401fa16636da00dc059006e006c05f80e906ba056c005807b003e001c6f580c500821c4a0adc0e7038200541ae815b1e3a154c86d849512ed03a61ae80e900161fdc00f8007046203142758177008205cc2f3800b06ba007c0bb80410b7a047c75141738a9205ca0bbcded153636da074c5b9002a0d74088804d01ce063a05fc03701ce016405f835d0092431c20b8091093a0d7402490c7002a373c20482870506123c58a40bf86ba012404880e7009202c41ae90c7017e1fdc11885491cfe15cc0db8f20816300541ae80911e35016601b801b070a02c402c80151dc601f46e0811501d23bac773816788120d4a074c35d070a03a4189904f099e3ba209ac127043103a603e81151b82068c2c789f10bce10244f0841f073603b42b48ee880fb0d7407b90c680b30c4c0bc4037802a00dc047816d01d20d7403e85b3218e04d482780070016016209ac35d002a023c86385b31bba413c0208405000e3d7c00585e91e1e29e44b4407d802a00dc047816d01d20d7403e90c702ce04d4003800b02ee061c2d48553092a060c2028b34830f3d946ef847f09fe06920bbc35d002a023c003800b218e064c3fb821b02ee16a42a983c7076a181c2ec85dd0402434a0bbcddf1e2210141c4413586ba005404790c71bba3d64020840500f60ed420f81351ebe17a43be4135802a3c3c6ee84050269059e1ae8015011e431c0b38177000e002c2d78059805622bc0c1805914463c5a0c1ca231b9905de0b3835d002a023c0c980070436002c2d7848311da248c3b6882b0356244478a416786ba005404790c71bba1014003800b1e1e04d47af81418bd215b426a41358326086c0d3407d82da005401b808f00360d748638dbf008201f2058c07b05e101f61c28303016100de0b680e900fa00da08cc8a3218d01f62d9835d209e3d342f4801503ae2ae47a2403782da006c7698f4b06ba00dc785800b000e3d2406285e71d1a0a4c48740379e9600547a280371e8e06242a94037802a2b6401b40598bd213fc202807d226e0162074c02b023201242c7801b06ba03a42f485e702da046c09a8edb218e00bc2028695166a13d424a839f081a001c0058f16826b163c511411b8bce3d22074c04906ba05b486380e9115e26ec1ae811b01223c2a08dc35d218e05046ec40e986ba0124863858f005e03a47a4411980560d74024858f218e0054085816d02ce3d12085c045008236a2043c0870215041e24080378e4a1e9a00dc0370a02006c1de8361008e045c2ae85af0abe455c0b6839d039a08e420f855b092a04642f485e708c21f743f1902307e60fec5498479026a091408381771e7e1aac08d417781ce2aa42eb411b893a0b7c79e410787de3c4a01bc01b0b5e0ef48ab855f073a046420f82a90a4e00541ae90c702da046c088803702ee011c7eb890f0a0a041a0bbc11102ed00de2f485e7006d05de0238fd7121e14141488fa482373c3c7ad8ddd043e2d3c582411180b6039c7974107851e270a00dc02b0035017e2988535137d00de7ad8f9b00b63e8a00dc10700be006c08d8037002a023c2d9835d07562a542f48183031a0d7425d8468806f16cc01b84ab1c9d00de2808177006e011c08b801506ba179c0758469036e044425a8ea082ef12cc2d9807b1e92179c0e683b307821e4c0bb80a91e9905de2d9835d0c5e11a4369826703a61d5208dc10700be006c08d800b02ee0eac0c18186831b431c703418780160d740c3801f1c09061e1ae800b00f6007c2b98e028307011c0c141778a020d741d5801f0361046e2d78a9500f6046c2f38f7f0ae63e1208dcf490bce12ba083c01b020e017c0bb84b314860f9c2bd807b008e045c00a811b1c7e39742f38a0d031a091a08dc015008e045c1ae81870e0e17a42f38fa308d206dc088811b1d65063600a835d08d2099c0db8111083e0b4c2948fdd051e3aca0c3c0151eb616cc1014177820e017c00a85af008e1c1c2f38167023e3e820b3c01514fa3d6a083c015008e0ee202fc05f003500de2d98a948037006c01b88d3020e0054047804706ba431c58e8e0080f3258c3748e908037005401b8ae702da03ac2578047002a3df47258f450bd201e47bd801b1d3a01d681b84da8037011c147801a806f059c528807502ce00dc1ae8469030e3c7a03ac07502ce140401b8117002a0d74234843f022101d603a8167006e039c71d8501022e00541ae846902220b4c4d481b71d1901d601b81170b6600541ae846900ea04420b3c037008e00540bb8553076a1254262841f0666056c5228e311e623a0c78785e70806059c147827f07e905de01b835d0b4611a203ac323048601d201bc047002a0d7401b8553076a125420f818d0a02) (q (ReplayFast.packedGroup 6 0x120400d8d6b13821d6476185ff05da1fdc1188ff91b9a0004044821280cb00840328045013e293c78c409f8042076c0328045013e3b1c1c3849500d2062204fc2ed03260c340c4406580ca076c0788287008a23440f4819305da0c34528811f1e41019642185e7008a076c00d876100021f8c0b0809f00ca28a40f440658f221dd43fb823100ca27340c381c682c30d742ce90db03d5027e00d835d08d206dc79b8d73013e3a1a0aec4ff06f9054627a850103d20bb428387f682230b8439f402181e200840888045084a073a088c111020a00840c88f0a8223109408880210322109c7904111884a076c036902b092a11041448761139901b627a850108460582010c1db004203c41ad81051e1e04442ce90db05aa3cca010c02103b60414022806d020a0e1403484951e26179c150406d83ea3c52010c1db0042154421280451f8e01b408f85e71e7901b61c2806909c21254176841d20550086022806d03b60e1400087c1004200342a281e102a21254034898b05b5008637c8fdb00021f0403681db070a10942a281e1092a01a46ba816502ba008413b4165884e375a0aec4271d110086144803d0dde1c4405281290afa070c0b289d1004103c60788015008a057c79440f181e20054082815d03b6253c034415d83b618cc18a80e502ba179c0e6415d808a07ca078c01502ba059c0b58f29002a18cc02280f11e3105ae00a815d020a3c3479586af11ae3ca2078c35f208601240784167802a05740e48f2c82bb076c0b3816b03a605720b5c1db02ce0d7c2348545031612540d8816b0aa20ba4270415d8b5a18cc128815c82cf059c08281db062a039402185e703e73c4c0f5c11f1e79059e0ed831502cd076e0378842825f3a0c00a8e8080970e8c1f6812f07d2012a03fc10f008e01fa0e9c5e71e3d05b61578591009205b2049c0010125073652083a50a8a029c1fd84f5092a0e841c0847681271f0404941c18bce13b20b6c42502d905462128aa90fa22344280847907e62254053414b9b320ea47c1408989ea1bbc38c86f30e3e0294094808907ba059402b8151029506e627883d8836310142018dd4821f0c540f440ad8a1602b408741a78f9e403c02480030e56140425841a58942163483887bf034902de84180b6834b11e437182ba80d714c4035404f8aae013a0cdc3ad21d9063e05a8009006500762b78579098e00720c6c48101a1062608f8f2a830f0d046ba4183851e15820bbc47f1e1505ce29a851282db01142a282f31fad059e4c080e482b7100c4ac414d844e085209ec4ff04ea43a48064129807a029429286f281eb3b3c07a8dd6820f12142a540938fc60a5203ec3ad169900c60158e3a803f006c018801f01ce01f404981070bd2367c11081290ec239aa083c09300fa007c073803100ea041c0f1810300820c5c8778af9092a38244728ae0820700043f187d1077643bc87a8495083e040a083c3170036041c0208af91a85041e073801b1b3e0eec2d486fb0a59024e00f80e700360a4408385e90bce024a083c01f052217d4421803100fa006c7e38041062e2be41108d3a80fb007c073807d0bd2041c7d4802b029a39aa083c5e9052217d4073801b1b3207940158d55037245aa03ec07d003e006c381832b1b2d01f600f88430522006c015882315ed007e083816d003e179c7b3401f820e006c0b68d81006204f418b8075070a43d411d82c3083e004400f8de300fa0884722407d8ec22b8c03e413d820e056c09e8f63005602fc722413d820e04f42db85e7046a066c733415b820e006c0ad85e71b35056e083801b1b0204f62db85f0820f05b40188075020e0624877410780ea12040838119808a0462083c075020e00ac72041198ec240c428a882b0a39040e22e83f508f20fec1bd408f8e4a20b2018c07514a200c4073808f1f1217a400d87031b15023e01884350062006c01580e71b1a17a44218d4a806301d4528816d1e96023c03a801b020600c47a6410b808a2682018c5e90b522a542c682f1201e1d84570852d1c76125425183c300623a32081c075023616a454a880505e21db428640e98fc62b82047c08f14a201d2047c08f02da3d1c0158e3b017f0114475408f803605b403a8a511aed01d600a805900ea00ac7184075808a000400a805911ae3cc202cc0590056039c00d801500ea023c6a64075808a16ac02281c100360054095807481632a1c71f408f8a7a398202cc01513f201140b68058810f0b4c474407d808215f42888fd680eb35ec0738d9280b300ac71f403789020f2200fc30302f1006e043801f14a2006a00fc35d002a006c04790c7003e00dc2f485e71f4500de00a858d0056042c37f401f802a006c047835d012200dc00d8059002a007a02cc015011e0d74048835d002a023c86380e7025a374a00fc0e7050e180200dc01b00b200dc03a800b01d601f4058835d017e01042de801e81bf13fc4d040bf86ba02fc85981770b7a059c75040bfa16605ca058c1a3002a02c47be80c50bd216f474e40758036016401b80bf01be046407580e90c820e1403a80411bd637c413e855309fe0a3c24a8b6308c101d603a8553076a1254262810280eb3e0c38984ff00e90466074835d09fa046478e8e7f0aa60a3c09e411986ba431c27e80e909660464022815b0aa60f1c24a88a31ca61c9c570415b9d3e) (ReplayFast.packedGroup 6 0xf642bc82f8818f004c7b180c382ce3d8205fc5b10b5e163c56480b19bb601040af8f5280b716c402d80b100ea3d6c2c78ac901fa3772058c33700b616c4058405b803216b42d2805b1f3a3ccc07380dd1f49016e2d2805b01ce0ff44e78f9e80b70064797805b155a03b202dc01900b502a60f18d8e813f16bc2d685a50b62030c04f85a5090602a405f85ed14a23e6a05fc483003216943008f2e8153120c00c85af0b5a02a452882df1e6502a624180e7015207940d785c9051613fc7cc409f8b4a16c42d685af0186006404f8f1b1eee0ff47bd409f8b4a16c42d685af0186006404f80bf1e31027e2d285ad0b6216bc061809f0902031a04fc0191e42027c7c040c78d9a00640638f1d01ce17a47c140c78d3a2bc43ed40c395b2030c7a58f431e8a3d1c46d8ac4818718047a78f5d1eb219c41d38667230e1ebc3d987f9100e170c31c85eb1eb503063ec87f316f102fe04f8f6e8153120c0d785c91f1d027e073848103ca06bc0d4828b1f121da47f188070fa61a3c31f408f813e39f474780a9011e3a4c00d8d59005602fc707409f9d1e006c6ac80a90b4200547488e95013e3a645648db5081200ac7078bbf03b2086c0c98e6e81533a347478e95002a1c6c748409f9d1e00542488e90811f00ac00a8e911c1e011434881028113160422282d8810709a422940699bca3a64240819c80bf023c0fb404d84be017c026851280c70c044af404f8ffa2bdc7dd8fb103ba072c5508231074228da00ec17d003a058c0278512809b02d42188180807708a409a403983fe0ce41e6803905920b1c2f085df04e600ea00cc04d09f201a4026801901062aac144829108ca179c0758ac900c63e12041c71d1ef101a61b8804c80a313fc808404d80d2013400c8041025a01447e34069809a006404484810106011c03486011bd902266fe861b1bd1020e7e385e7050a020c6fe40518bce0a140418f78809b0064026804100a2120407e808391a240c400086fd15760a34416808880a3010407e811f1f8e1bf47d085e905a602a2026c01901061684009835b00a212042e880c11bea381c04f8e030ae6013470240c18bce146403440838032020c060811d00a2010408f40c18182010437e90311f8e000414685e70fc620b47d08a290c56120404440c19bfe381424088d100d1020e00c808300821bf48188fc7000204ac169828d0bce20b4054848111a22aec044c0890c7d02a600985a1030e3e8a041c5a106b6014424088d10ba201a42348e0680d312042e885e715720f544878fdf09ee1ccc403828d01a618fc17d81ad02a90146009835b1bfa179c2de8fc7033206da00cc01904560dc4041897d042a2c4c23282d304622aac2f38bf7051213e4061402f87f602a200cc14b0032014403485e7018200bc020811f0082094c0208015206204b41448f7301d21102017c01506be379c0a1802f090611a416f8df681830d7c060804104a6047c8188289025a030e7c284591d41030601780c1041a047a060c2370796120c02381b500021be481880db075220b439980c10c79014600a80690bd201447ba8df907ca3bd2034c0150b1a1ed40348fc70082070a034c0d1022a3f1a00cc0c30b42004c0a580690bce006402086fd05a618cc1af859b042e08641148609031100661af858508d2380c00c84131c09030e0a585a100d2140c3458047018d01a64878fe70b7a0a2414887331f8e011c02080c300d236ca0a5c19102de0c54041c01508ca059411584650bd203ac2f38ac9042a08f41248483032a052c0418682832305bc00a81bf062a0594402858d0f6a06440e1cdf52276379a0dfc16f062a014602880d1121e3f1c4028289051e0a4402087371b6e01a46f740518bd203ac2f3848300a2381a0ddc5a1001e2364088828082df0d7c064816e818f047c37f80cf0b190066319801520d20e0c00c90d908962a3c063841915a6124a068c4830fa6243c1e99187086e1cc41d380c1818203420a1c0150cee37ca01cc039028506de02080471b8906c605a824f013205fc413409f8b52168404f80130c8e451c88a40af890202bc4d9419d80821d620ccd0b31b7106460208000831700543458eac82e708940dd82630421053e198814f028e1b640b9414b874e17a40a5413586de04d20c4c4c30d65061e369862f06120c340df4183882202e20bbc62f112e05ae26b84471379059e2f382b28153066442380a882cb179c2f48f9682c308c4563414383fe0f340e841218ffa04847f340398b4207fc01c4121a0163eec0f640ad868a02b208cc361028503c6062835681d300541b1409f802a0bda044c2f50241007e0d1801e80bf002402f407f802a067203ac1051e1d01a606384c08043008403a806900fe38c203ac0211c7217a401081051c5601a47188e350d6e0f54403890f0c7e0a3c14884791c1a161c71b40698042027c08280211c5638d42f3880500d21abc71b40698042022403a8e3507aa402c03685bf00d102260108089013f29447164089804238d401081051c560f540448fdb229638da044c105004238ac03a85e70036351c2d7835d0c5e413c09281b71c66060c70640758042124471c4065893e1abc074402181e2008403280751e490196010810500ca076c04481771e163c34022835d003635ac08c875910ca3c5473e85171e210226786804506ba)))) (q (q (ReplayFast.packedGroup 6 0x16642cb8157028e052417f80710a6203a628983750aaa19b206ec35f0b320d742cb80e101ce034c06d800505ce053a06dc0d30222067a031c009024e08b4031821681a7165c02a817881a3055c12e895e819f08644078215064211f2066c02f2125031e2018f5a81830304061c2c1057e063a060c32100120d2c03b82ff12bd02fe16382c5031d02a619383290131029e0178842814b128c09d40a3805e42a204fc02f0d990236017858c810f016c00c810500ad01be017858280cb00bc2de405b805e01ba02bc02f00aa388402d80571c760444032806f8b060082032c5a111b20a04007405b805e22bc7e34057805e16343da913b1c850156017870680a700640738020807700bc7e3403180623d0a01bca511e9900be043806f005e13cc3e484d90b62090c12081c50836086427182d303de04dc0ea402f805e179c0378087013e171c023805300b6092443387b9005608ac1698f530dfe1e4413d803b1e920d6c00981771ece0a4c01b8691205e3d6a01dc03b02321eaa029c02f0bce01bc01d8053159208f42d08f6102360ebc5288065002a3d6a029c03b005e027c2e380470bce378405286ef0e320154029815300ad014e10d804700761be43a6851b0e3e02941ef83e300a602340b0813080ab011c01d85e71bc21bbc38c80a502a6015204fc02f0bce01bc043803b03261fdc10d822b046209246f0805b177e0f7c094406f805e01bc043c105010d00ee082803b010f17a42f3802f1ed101f6543802080e703940068178808713cc04f403b8146021c01d8073003201f402d804312fa179c6f080a7025a046a053c1fd00160d344bf82c713bd010e00c82d305da171c02186fc80fb021c039801900f9028e03980a3111e1a8a051c07305c600fc11284a4810f01cc2798087013f00fc0a2408780e600ec0f785b1101a090c3e481d50456086414481c5010d00fe171836480771364039801910ce09243dc821b0456089401d87f705a600fc03ec5e71afd00fe00c800b03fa01f402481bd058e00cc05185e71bc23b6c01f815304f20c9402a407d80320b6c048841702360d7c2478ad9023221f2039c02f00df0414039838f0fee0924543805a80cb179c0538f5280b7179c721404b8c66041c239402f805e012c00c80e70bce00840158f288097006401780e70bce012c798831501fe011c08f82530dfe3cf474384971399012e01780e70032115c00680210bce219c12487b9101e1fdc16982e90466140480b8f3d0da6135c0b586170c52107c117834f205500de1f6849f0fc900be01780450bce17a400c806f066e39a2017c01913f20084013d0050f7100960f281e31b3100760158020801b16942d6805b006e003400e80e7004a009c0f280cf2189009e01280e702823ea2012c49f023e452c3c587911f76403c0ba401d806e0064010800d00b616b42d28595003a3ce43dc82d300ca405c0a88f3a803b00dc00c802100b6003404f85af0b5a165c2c787b905a6009401382ed003a3d041838e88804f00641198501008e03d400880271e79007617684fb018a0072012caf10da1007657c801c801b00dc02d809f0b5e16b42d2804b004a039c0068f9301ba3e62006c5af01ce00342d285970b1e0ff48a58f950f2213fc807825708be3aa423c90b3070600bc7774025813e012c006805b006e00642d785ad0b4a165c0108f2b1e4e1ee400382d3004a3cb427f85e900323fa42a18791034e0a7a025c037009616942d780a90b5a1f2c03e40a983ca02a203ec0e71b2214f47cc404b813e00dc00c805b0b5e16b42d28f2b1e4e35bc0f3844300962be414f80470919012e2d78037003216947938d6f03ce16b47958dd10082123201bc0370b62016c2d785ad0b2a012c03e80bf1ece390c24f8429008a030c7b440bf8b6216942d685af00b6012c03e80bf1ec6070472040bf8b6216b42d7809f00b6012c03e858f0bce02fc4218e44817f179c276846b017d01f67a980cd1c79012e06385b10b4a016c04f85af0b5a165c2c7804b1ea23d4c2f388d70eda01f418180d121660302068c011001a376c1758d7880fb179c2c687cf0a321cac00884091bb5012e2d8805b013e16b40258f6700fa034407e8de281a30a742f385ad0b62165c2c780112166048474b407d8f523d9a025c0c7006e16c402d8595093e012c2f385e91ed2054439384608097016c24f85b10b4a027c2c6900f1062012c7b08edb08da35fc27d82db034a3a52025c05b093e16c42d2858d201e20c43df807d055a0e44025841f080e3a4a03ec05b006e027c2c7846d08d616942d885950b1e0acc0088d3d00fa10240a8919c818f00dc2d885a500b6027c2d785ad0b1e3c347888f151e26127c2f3858d0f7e422c2358d6a818705443ef407d8186127c03e85b51b0501f624f807c8187127c7b28ddf09fe01043ef407d88da0fb403e40bf88da352201bc05b0b6216b42d7809f002616942c780371ec6030c7a84037817e16c42d685af013e016c009858f006e3d4c2f38519060613ec060cf55081e3a3a01bc0bf00b616c42d6809f0026163c06980370096059c74a4037893e00dc27d8edb018220c201bc5e7006d02fe02d85b10b5a16bc04f80130b4a163c05f80c701a603440b38d7e81a7165c2c78f670bce048428c8e9721660a72068c3ad002605a48a487bd20161a7423c90690896) (ReplayFast.packedGroup 6 0x414001800d047601647ab84a1004643fa02fc009003a286c001800d047601640828f57020a000c006823b00b2002402f8f52806313ac7a5400d80b204140048a5108ae00740248005001a075c234807509463d2a006c0590012294408280611e86115c006803080c3007400484a100ea01cc528810500b2115c56c809b00c2376203ac00914a2041400e8049000a11a40fc8c9a80e7041402c800914a201960378f0a80c30164082800914a2115c00e81d700822c4202dc009079e0072027c049009d0026004805980ca0072014c049000600a2004c105001100f68a78f488013002403780c9007a03dc013cec30042011c013403d8192036a004c01d00ca002401dc06f00e9002600c8009020a0b4c02487b91592015c01e8ddc804b0154039401d80aa00ec00e8019004900ee082801d018a00ec2ff804900a32b2406d403b83460074012c0c500e5007600e8025007600640828e8c804b015452880250076000c00c80df02e203440cb4025804a00ee01d806f003a011c14c401d80a2415400e800300b2041474880c10012287c043405980320144065805501c9014608b8051020a037c00c806f1011014608b8051020a3a5400c806f0ba9014603b8117003a0124002810500a200642408813013e0164234826080a3045c024800300b6219c3dc8249147e086c17f82d3027e0264135822f00c20e0c23c88c100a2216a03bc5b9014e01e4811810500ee383c50b8019004101de0248005019200342cd8105003a0e1400188670f72092451f82ff05ce04fc44f8099083e0adc218826b160a41cc03b86110db6096c329807b045e018405a837f03720b4203dc0191305016600c80031d7605c474c401d803a009600c8105011d0076012801d1d010096082808f000603a400d823b00b2039c012809680b3000c074804900b2007c2d98081017a402c03d40e9820a023c07380e90196045c7538eab00be1d6a074c04908ae062c205812e81c3041473e40df9cde03247484031817e00c204dc0df013e3d2c04088072016026c56440df9e860d7407d406d803e16cc0d18015070a00c405f806d03ad019e03380dd80de3c32033c06701ba0dc47a140dd943a3d4a033cf53008e3b5418a81bb1eae019c7a140db81a600ea06cc0a700ad035e23f8084817326f422680b881a7011c4bc40a3880a028a017c02f145d034601782a2819f00bc0cd40cd805e037a061c02f02b90306017816c817f00bc08540bd805e04f205dc02f134102b60178518815300bc12a409b805e03ba04bc02f2189025601782e4811300bc4524085805e2072041c02f0ef902060178fe680f300bc3ff4071805e0fc2035c02f07f1018e214805680a708ac433404f805e0482026c02b00ad00fe01788048073168401c403d807a00ea000d0c70b262b24000835f020a0d6c56c8283091e21ba000c00100b6014c3dc854d007e03040848063009a12dc0274053849202d404b8fd8809f063c104835b0b320d742cb86d30342282c332404d816a0414002818f0412013c20080f9009a02a4153404f830a0dcc04d404d800a042415f80f880670b4c004c02f1fbd00062cc85970012013419e8345009e01ac029807900e2000414482bd05820afc0418033017a02043318089010a08c4066408986ea15e41af835b02f61a14437408580a6001410c821505de04340a44081809a0024027806b00e2000403c82bd00a60d140404001805e0d7403c805306be0d6c2cc85970cd2108434088390a2610cc042824b100a1a14000888107d621fa041c5990b2e03ca038c009009a013c03c806b00a60d142cc859700e20af4040838b001201ac03882c1057a01e41a2808110e221ac06c886881030d741af883906be0d6c24586c306b221d2038c07906be16641ae859701c201c203cc35b06ba0b34167867d0cf60f42038c35f0b320d742cb8669084220e426484e702720b14436886b01ae21a2035c35f0b320d742cb8063018619a421084c901020252031c2cd059e063a027c083009e3a240738088809f0d7c08282ab06ba1334026804f015a3cac14780e710ee01e405f886c809f00bc1af835d1f1e0a3c7e3804f008a397a026c02f06be04141ae806b099a0aac0318071010602240268f8f051e013a026c35f06ba02b47cc828f09fe013443c40ad89420a3c43b408986be0d6c7608ea315123ad2041c02f01d901c61af806b00c60414155835d099a01c443b802f06ba01e40418089093e3f1c0228e1281130d7c1ad835d1d4e3a7470a8045084a14a47594083805e0d7c1ae84a70946210c72a4079805e0d7c03c80831086397a041c02f06ba12844218e5880f30d7c1ae8ead1c363b042148eb480e30d7c1ae8291051e01e47568e1b08523b02031c05300e2020c03182ca810701c4029833b017501c602980b500e205fc127809880e3014c05a807100c60272038c053016a0024044805300e200141ad834703f602b420a407180a601c4041807680e30d6c0048a5912be14fc0ab8453036201dc137842b082901ae06d80d300e2008405a809902fe1fdc08282a5016a0014004806a80e3034c06d8105000a00240738071016a02640bf82a500d701ac068854d00ed01c606d80cf01ce034c06d835f0b320d742cb800901c20374038814d00ed01ae074815900d503a61af85990b2e03a2038c35f000a)) (q (ReplayFast.packedGroup 5 0x86c0d58f110456377c0598f60801f001412485950c62003c20f8617065e0282007c5910f7e12a41c683910742003c27a8467232601c2007c4950b221cd4433821b0002006c23c8aa7001e240403d81ab01c1003e011800f1b7d000606c835f10ce0004115801f005e34f2000c001066e35aa000c039005200040178dd88073029c02b8867007e1db410d84830356021401bc403023200c61158f128007000c025402980060b6a011c00315f1007e0018090803b000c239401b800611c2005c00308e900260018476800f000c0034005800600140378f170016153c00d4005803600547ab8d83001200147a6401b800a00dc7af400f86b603c2006c01103050006001800080130ea400480a31bc90026004815b1ed100261d4841f084a015c4338249043608ac78b8f69080602a448e86191eca16943094005800a00bc6f2400586e201bc78b40038012115c00e80d50196008c52881050052016400f8f4b0b66003402480050006006c01881d7017e02ec02b804100da376478585fd001e08ac8a080b702e500c602c800914a2007c0828023005200c200fc0390046007c27585b3009201fc08280590012007406a802b159222bc06680691b0500e6011810500b200ac03e8056803f00a4082802300b2007c014810500b23d9c011800d0012115c024801b00560e545648d8104e2015c31a840903b22efc0998edc803f007c78a402980520024071801c805301640048105001a00e47b2802300523d8c2d984ff017e013201cc02300520164006810509d63d8a014c02300b200343208029020a007c7884029803a0a4c0118059001a00240248029003635f48b880411592377a014c0230b6e00a40f7804903e200e4006804f00863662027c01d001204040524039820a002400e82930946008c02c800d003635f413282568047016c006802300b204147a84023820a002402c805b003a012400280231eae11a40718f548047002401180358902204a011c05900b604147a9400d806a000c006823b00b204140048457003a035401183190072326c05783428047008c0248a5a8073007402c8105006a000c006823b1af2040400480a51ea900d6006800300120074027800d21e211e40118003047601640828009003a012400286df21b63d52011c003001a08ec02c81050012115c02f806100463c3401c8d788047007400484a100c2041402c802303662b8402b87d90fe600d40fb8d7e806b008c02f800d00b204140048457003a03541e690f10072030c01a80411b9901860118009003a0404240818d0e621f6447d402380be003402c81050012115c78b80230072360a011c009003a) (q (ReplayFast.packedGroup 4 0x14c0454003800a002c001800d0b3e0154769881f1db100360058050800b002c001835b0b42004c00680ad1db6024c39480051db900362d08ac900aa36fa005c02f0012000c240800b1b9a29446ec835b0b42378404f8de3006a0016234800480171204004800b001a08ac0c985d1000900360108f0b10ce28fc01b80ab0009002e24080090376008478987b9147e0b4c40d80048013068c0128009150e28fc02b4009800a000c19b80628007000c01580d8800702c40008f4f00063d0c06b84031ea5000e1b880dc80030054000802f00ce376a000c03900060024000805710ce3d24006800f0009000600180010072109400580951e8d003e10d822b01663762006c03f000600e418a8112801710940228009000600e411e803d01050026001803900c9000e000801701b2003c319800300160024006842b08620cb2006c24910ce1ee417f835f000e027400985fa800718cc09283150492219c3dc84f50d4e000c24a84630246043c0238011083e007c006805d013900461c88fd100d5003612488670c2a007c13680110171000e3538633003a000c0ef800d0856007a007c005007e1db404687bf00f22124811800101b2219c10d87b905a6092400b800f024a006c1d68fad019e125400484f50c3e022401886c7005a007e50886148037) (ReplayFast.packedGroup 1 0x1bc0008019004200cc3dc4001820a000c000803b000600040028f45018e120c042400586b6004c003400380160024013800301a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33778 : (runProg 6 (evenMask 217) (s33778,get4 s33778 0) p33778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h37 h50 h51 h57 h58 h67 h69 h74 h85 h89 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u26 := (R u58 (R u25 (R u10 Z1317 10) 25) 58)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s33778 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3771,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1035,(R Z5242 u26 26),Z1035,Z1035⟩,⟨(R u37 Z1929 37),Z5992,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R Z2759 u50 50),Z7021,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z314,Z4656,Z314,Z314⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5370,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u58 (R u10 Z2146 10) 58),(R Z6274 u118 118),(R u58 (R u10 Z2146 10) 58),(R u58 (R u10 Z2146 10) 58)⟩,⟨(R Z3101 u122 122),Z7311,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u10 Z567 10),Z4935,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1548 96),(R Z5591 u26 26),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u37 Z2313 37),Z6566,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3326,Z7477,Z3326,Z3326⟩⟩,⟨⟨Z765,Z5077,Z765,Z765⟩,⟨Z1762,Z5742,Z1762,Z1762⟩,⟨(R u112 Z2481 112),Z6816,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3530,Z7757,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3830,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1119 u21 21),Z5261,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1978 37),Z6046,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R Z2864 u55 55),Z7069,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4772,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1405,Z5405,Z1405,Z1405⟩,⟨Z2204,Z6322,Z2204,Z2204⟩,⟨Z3134,(R Z7357 u118 118),Z3134,Z3134⟩⟩,⟨⟨Z627,(R Z4984 u26 26),Z627,Z627⟩,⟨(R u96 Z1599 96),(R Z5633 u26 26),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6646,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3385,Z7529,Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5125 u26 26),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6885,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R Z7825 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3863,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1186 85),Z5301,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),Z6100,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,Z7101,Z2999,Z2999⟩⟩,⟨⟨Z404,(R Z4828 u26 26),Z404,Z404⟩,⟨(R u96 Z1445 96),Z5459,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,Z6376,Z2231,Z2231⟩,⟨Z3182,Z7397,Z3182,Z3182⟩⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨(R u96 Z1646 96),Z5673,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),(R Z6726 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,Z7566,Z3433,Z3433⟩⟩,⟨⟨Z936,Z5158,Z936,Z936⟩,⟨Z1851,Z5836,Z1851,Z1851⟩,⟨Z2648,Z6936,Z2648,Z2648⟩,Z3651⟩⟩,⟨⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R u96 Z1229 96),(R Z5340 u26 26),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6164,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3044,Z7157,Z3044,Z3044⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4891,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1500 85),(R Z5520 u26 26),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2269 112),Z6428,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7444,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z721,Z5058,Z721,Z721⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨(R u112 Z2435 112),Z6783,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R Z7618 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z991,Z5204,Z991,Z991⟩,⟨(R u37 Z1875 37),Z5891,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2679,(R Z6966 u118 118),Z2679,Z2679⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z5247,Z1039,Z1039⟩,⟨(R u37 Z1934 37),Z6006,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R u119 Z2831 119),Z7036,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z321 u3 3),Z4741,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨(R Z2183 u122 122),Z6287,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3107,Z7318,Z3107,Z3107⟩⟩,⟨⟨Z599,Z4942,Z599,Z599⟩,⟨(R u96 Z1558 96),(R Z5595 u26 26),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z6578,Z2328,Z2328⟩,⟨Z3333,Z7488,Z3333,Z3333⟩⟩,⟨⟨Z772,Z5101,Z772,Z772⟩,⟨(R (R Z1786 u33 33) u51 51),Z5746,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6843 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3553,Z7768,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z178,Z3847,Z178,Z178⟩,⟨(R u85 Z1126 85),Z5265,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u119 Z2009 119),Z6064,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2873 119),Z7081,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z372,Z4778,Z372,Z372⟩,⟨(R Z1409 u89 89),Z5413,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2212,(R Z6330 u118 118),Z2212,Z2212⟩,⟨Z3150,Z7364,Z3150,Z3150⟩⟩,⟨⟨Z634,(R Z4989 u26 26),Z634,Z634⟩,⟨(R u96 Z1604 96),(R Z5638 u26 26),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R Z6654 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R Z7534 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),Z5131,(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50)⟩,⟨Z1822,Z5785,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6894,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z7842,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z247,Z3869,Z247,Z247⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5306,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2065 112),Z6118,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,Z7128,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4839,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1452 96),Z5476,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2237,(R Z6384 u118 118),Z2237,Z2237⟩,⟨Z3224,Z7404,Z3224,Z3224⟩⟩,⟨⟨(R Z666 u69 69),Z5030,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1650 96),Z5681,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6735,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3443,(R Z7592 u118 118),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5183,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z5856,Z1856,Z1856⟩,⟨Z2664,(R Z6941 u118 118),Z2664,Z2664⟩,Z3663⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4072 u26 26),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1238 96),(R Z5348 u26 26),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2116,Z6236,Z2116,Z2116⟩,⟨Z3049,(R Z7166 u118 118),Z3049,Z3049⟩⟩,⟨⟨Z542,Z4911,Z542,Z542⟩,⟨(R u85 Z1507 85),Z5540,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2279 112),Z6444,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7451,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z736,Z5062,Z736,Z736⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5707,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z6791,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R Z7626 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z1005,Z5221,Z1005,Z1005⟩,⟨(R u37 Z1885 37),Z5946,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6994,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5253,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7058,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z334,Z4751,Z334,Z334⟩,⟨(R u25 Z1375 25),Z5381,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6294,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3114,Z7325,Z3114,Z3114⟩⟩,⟨⟨(R Z614 u74 74),Z4950,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1573 32),(R Z5603 u26 26),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,Z6594,Z2340,Z2340⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨Z777,(R Z5116 u26 26),Z777,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5751,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2508 113),Z6854,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3560,(R Z7782 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,⟨Z1148,Z5276,Z1148,Z1148⟩,⟨(R u119 Z2023 119),Z6077,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2933 113),Z7088,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z378,(R Z4786 u26 26),Z378,Z378⟩,⟨(R u32 Z1418 32),(R Z5434 u26 26),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2219,Z6343,Z2219,Z2219⟩,⟨(R Z3156 u117 117),Z7377,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z643 u9 9),Z4997,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1624,(R Z5650 u26 26),Z1624,Z1624⟩,⟨(R u112 Z2376 112),(R Z6682 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3412,(R Z7547 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z922,Z5140,Z922,Z922⟩,⟨Z1837,Z5799,Z1837,Z1837⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6900,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3635⟩⟩,⟨⟨⟨Z262,Z3873,Z262,Z262⟩,⟨(R u32 Z1209 32),Z5317,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z6134,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7135,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26),Z4848,(R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26)⟩,⟨Z1463,Z5493,Z1463,Z1463⟩,⟨Z2241,Z6400,Z2241,Z2241⟩,⟨(R Z3236 u55 55),Z7410,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z671,Z5047,Z671,Z671⟩,⟨(R u96 Z1654 96),Z5691,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2410 48),(R Z6743 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3449,Z7599,Z3449,Z3449⟩⟩,⟨⟨Z980,Z5188,Z980,Z980⟩,⟨Z1865,Z5863,Z1865,Z1865⟩,⟨Z2671,Z6950,Z2671,Z2671⟩,Z3670⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4448 u26 26),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1245 96),Z5357,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2131,Z6254,Z2131,Z2131⟩,⟨(R u58 Z3054 58),Z7297,(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨Z554,(R Z4924 u26 26),Z554,Z554⟩,⟨(R u32 Z1521 32),Z5561,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6542,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3318,(R Z7456 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z741,Z5066,Z741,Z741⟩,⟨Z1752,Z5720,Z1752,Z1752⟩,⟨(R u112 Z2473 112),Z6799,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3500,(R Z7736 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z1018,Z5233,Z1018,Z1018⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5958,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2744,Z7000,Z2744,Z2744⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5257,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1974 u101 101) u118 118),Z6030,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2840,(R Z7063 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4763,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1385,Z5393,Z1385,Z1385⟩,⟨Z2193,Z6310,Z2193,Z2193⟩,⟨Z3121,Z7331,Z3121,Z3121⟩⟩,⟨⟨Z620,Z4974,Z620,Z620⟩,⟨(R u32 Z1579 32),(R Z5622 u26 26),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2345 u101 101),Z6630,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3372,Z7522,Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5120 u26 26),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1813 u67 67),Z5765,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2518 113),Z6873,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3595,Z7796,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3859,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1177 85),Z5290,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2041 48),(R Z6082 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),Z7094,(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z383,Z4804,Z383,Z383⟩,⟨(R u32 Z1431 32),Z5447,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,Z6350,Z2226,Z2226⟩,⟨(R u58 Z3165 58),(R Z7383 u118 118),(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩,⟨⟨Z648,Z5007,Z648,Z648⟩,⟨(R u32 Z1642 32),Z5661,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6712,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,Z7555,Z3424,Z3424⟩⟩,⟨⟨Z927,Z5145,Z927,Z927⟩,⟨Z1846,Z5811,Z1846,Z1846⟩,⟨Z2628,Z6925,Z2628,Z2628⟩,Z3642⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3877,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1216 32),Z5335,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,Z6148,Z2084,Z2084⟩,⟨Z3032,Z7143,Z3032,Z3032⟩⟩,⟨⟨Z519,Z4873,Z519,Z519⟩,⟨(R u25 Z1479 25),Z5506,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2255 48),Z6416,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3256,Z7417,Z3256,Z3256⟩⟩,⟨⟨Z706,Z5051,Z706,Z706⟩,⟨(R u96 Z1658 96),Z5695,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),Z6766,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,Z7612,Z3455,Z3455⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5197,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1869,Z5868,Z1869,Z1869⟩,⟨Z2675,Z6961,Z2675,Z2675⟩,Z3697⟩⟩,⟨⟨⟨Z303,Z4496,Z303,Z303⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u26 26) u57 57),Z5363,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u26 26) u57 57),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u26 26) u57 57)⟩,⟨Z2136,Z6266,Z2136,Z2136⟩,⟨Z3077,(R Z7302 u118 118),Z3077,Z3077⟩⟩,⟨⟨(R Z562 u67 67),Z4928,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1534 32),Z5581,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,(R Z6550 u118 118),Z2305,Z2305⟩,⟨Z3322,(R Z7469 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z748,Z5070,Z748,Z748⟩,⟨Z1757,Z5730,Z1757,Z1757⟩,⟨(R u112 Z2477 112),Z6809,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,(R Z7749 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z1024,(R Z5238 u26 26),Z1024,Z1024⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5974,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2754,Z7008,Z2754,Z2754⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,(R Z5243 u26 26),Z1036,Z1036⟩,⟨(R u37 Z1930 37),Z5994,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u119 Z2821 119),(R Z7022 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z315,Z4734,Z315,Z315⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5371,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u58 (R u10 Z2156 10) 58),(R Z6276 u118 118),(R u58 (R u10 Z2156 10) 58),(R u58 (R u10 Z2156 10) 58)⟩,⟨Z3103,Z7313,Z3103,Z3103⟩⟩,⟨⟨(R u10 Z579 10),Z4936,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u96 Z1549 96),(R Z5592 u26 26),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z6568,Z2314,Z2314⟩,⟨Z3327,Z7478,Z3327,Z3327⟩⟩,⟨⟨Z767,Z5078,Z767,Z767⟩,⟨Z1763,Z5743,Z1763,Z1763⟩,⟨(R u112 Z2482 112),Z6817,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3531,Z7758,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3831,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1121,Z5262,Z1121,Z1121⟩,⟨(R u37 Z1988 37),Z6048,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R Z2865 u55 55),Z7072,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z353,Z4773,Z353,Z353⟩,⟨Z1406,Z5409,Z1406,Z1406⟩,⟨Z2205,Z6324,Z2205,Z2205⟩,⟨Z3137,Z7360,Z3137,Z3137⟩⟩,⟨⟨Z628,(R Z4985 u26 26),Z628,Z628⟩,⟨(R u96 Z1600 96),(R Z5634 u26 26),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6648,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3388,Z7530,Z3388,Z3388⟩⟩,⟨⟨Z883,Z5127,Z883,Z883⟩,⟨Z1819,Z5780,Z1819,Z1819⟩,⟨(R (R Z2574 u118 118) u122 122),Z6886,(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,⟨Z3616,(R Z7826 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3864,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5303,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2058 112),Z6106,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R Z7102 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z405,(R Z4830 u26 26),Z405,Z405⟩,⟨(R u96 Z1446 96),Z5464,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,Z6378,Z2232,Z2232⟩,⟨(R Z3207 u122 122),Z7398,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z660,Z5024,Z660,Z660⟩,⟨(R u96 Z1647 96),Z5674,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6729,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,Z7588,Z3434,Z3434⟩⟩,⟨⟨Z941,Z5160,Z941,Z941⟩,⟨Z1852,Z5845,Z1852,Z1852⟩,⟨(R (R Z2649 u50 50) u51 51),Z6937,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3654⟩⟩,⟨⟨⟨Z290,Z3884,Z290,Z290⟩,⟨(R u96 Z1232 96),(R Z5342 u26 26),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z6166,Z2110,Z2110⟩,⟨Z3046,(R Z7158 u118 118),Z3046,Z3046⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4893,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5526,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),(R Z6430 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7446,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z723 u74 74),Z5059,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1723,Z5704,Z1723,Z1723⟩,⟨(R u112 Z2436 112),Z6786,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,Z7621,Z3467,Z3467⟩⟩,⟨⟨Z992,Z5211,Z992,Z992⟩,⟨(R u37 Z1879 37),Z5895,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2680,Z6969,Z2680,Z2680⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1040,Z5249,Z1040,Z1040⟩,⟨Z1941,Z6008,Z1941,Z1941⟩,⟨(R u119 Z2832 119),Z7053,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z322 u3 3),Z4745,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u25 Z1362 25),Z5376,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R Z2184 u74 74),Z6288,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3108,Z7319,Z3108,Z3108⟩⟩,⟨⟨Z600,Z4946,Z600,Z600⟩,⟨(R u96 Z1559 96),(R Z5596 u26 26),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2331,Z6580,Z2331,Z2331⟩,⟨Z3335,Z7491,Z3335,Z3335⟩⟩,⟨⟨Z773,Z5104,Z773,Z773⟩,⟨(R (R Z1787 u3 3) u33 33),Z5747,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),Z6846,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3555,Z7776,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z180,Z3848,Z180,Z180⟩,⟨(R u85 Z1127 85),Z5266,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u119 Z2013 119),Z6066,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2876 119),Z7082,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z374,Z4779,Z374,Z374⟩,⟨(R Z1410 u89 89),Z5414,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2214,(R Z6332 u118 118),Z2214,Z2214⟩,⟨(R Z3152 u117 117),(R Z7365 u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z638,Z4992,Z638,Z638⟩,⟨(R u96 Z1605 96),(R Z5645 u26 26),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),(R Z6656 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,Z7537,Z3395,Z3395⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),Z5135,(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50)⟩,⟨Z1824,Z5786,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6895,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R Z7848 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z249,Z3870,Z249,Z249⟩,⟨Z1191,Z5308,Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z6120,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7130,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4842,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1456 96),Z5477,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨(R Z3232 u55 55),Z7405,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z668 u69 69),Z5031,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1651 96),Z5684,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6738,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,Z7595,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5184,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1857,Z5857,Z1857,Z1857⟩,⟨Z2668,Z6944,Z2668,Z2668⟩,Z3665⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4204 u26 26),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1241 96),(R Z5349 u26 26),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2122,Z6238,Z2122,Z2122⟩,⟨Z3050,Z7172,Z3050,Z3050⟩⟩,⟨⟨Z545,Z4916,Z545,Z545⟩,⟨Z1508,Z5541,Z1508,Z1508⟩,⟨(R u112 Z2280 112),Z6446,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7452,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z738,Z5063,Z738,Z738⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5712,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z6793,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3495,Z7632,Z3495,Z3495⟩⟩,⟨⟨Z1014,(R Z5222 u26 26),Z1014,Z1014⟩,⟨(R u37 Z1886 37),Z5950,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2736,Z6995,Z2736,Z2736⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5254,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1968,Z6024,Z1968,Z1968⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7059,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z335,(R Z4755 u26 26),Z335,Z335⟩,⟨(R u25 Z1376 25),Z5386,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6296,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3115,Z7326,Z3115,Z3115⟩⟩,⟨⟨Z616,Z4957,Z616,Z616⟩,⟨(R u32 Z1574 32),(R Z5610 u26 26),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2342 u101 101),Z6596,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3352,(R Z7496 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5117 u26 26),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z5752,Z1796,Z1796⟩,⟨(R u113 Z2509 113),Z6868,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3561,Z7785,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3855,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5278,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2025 u101 101),Z6078,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2936 113),Z7089,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z379,Z4787,Z379,Z379⟩,⟨(R u32 Z1419 32),(R Z5436 u26 26),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2223,Z6344,Z2223,Z2223⟩,⟨(R Z3157 u117 117),(R Z7378 u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z4999,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1628 32),(R Z5652 u26 26),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),(R Z6684 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3417,Z7550,Z3417,Z3417⟩⟩,⟨⟨Z923,Z5142,Z923,Z923⟩,⟨Z1843,Z5800,Z1843,Z1843⟩,⟨(R u113 Z2615 113),Z6917,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3637⟩⟩,⟨⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u32 Z1210 32),Z5318,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),Z6142,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3026,Z7136,Z3026,Z3026⟩⟩,⟨⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26),Z4854,(R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26),(R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26)⟩,⟨Z1466,Z5498,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z6410,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u119 Z3248 119),Z7413,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u10 Z676 10),Z5048,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1655 96),Z5692,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),Z6746,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,(R Z7600 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5194,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1866,Z5864,Z1866,Z1866⟩,⟨Z2672,Z6952,Z2672,Z2672⟩,Z3672⟩⟩,⟨⟨⟨Z299,(R Z4460 u26 26),Z299,Z299⟩,⟨(R u96 Z1247 96),Z5359,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2133,Z6256,Z2133,Z2133⟩,⟨(R u58 Z3055 58),Z7298,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z557,Z4925,Z557,Z557⟩,⟨(R u32 Z1522 32),Z5573,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6544,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3319,Z7459,Z3319,Z3319⟩⟩,⟨⟨Z742,Z5067,Z742,Z742⟩,⟨Z1753,Z5723,Z1753,Z1753⟩,⟨(R u112 Z2474 112),(R Z6801 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3503,Z7739,Z3503,Z3503⟩⟩,⟨⟨Z1019,(R Z5235 u26 26),Z1019,Z1019⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5966,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2748,Z7003,Z2748,Z2748⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨Z159,Z3827,Z159,Z159⟩,⟨Z1095,Z5258,Z1095,Z1095⟩,⟨(R (R Z1975 u101 101) u118 118),Z6038,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2852,Z7066,Z2852,Z2852⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4767,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1395,Z5394,Z1395,Z1395⟩,⟨Z2199,Z6312,Z2199,Z2199⟩,⟨Z3125,Z7353,Z3125,Z3125⟩⟩,⟨⟨Z621,(R Z4979 u26 26),Z621,Z621⟩,⟨(R u32 Z1580 32),(R Z5623 u26 26),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2346 u101 101),Z6632,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3375,Z7524,Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5122 u26 26),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1814 u67 67),Z5766,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6876 u118 118),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3596,(R Z7818 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3860,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5297,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2044 48),(R Z6084 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u58 (R (R (R Z2968 u26 26) u50 50) u57 57) 58),Z7097,(R u58 (R (R (R Z2968 u26 26) u50 50) u57 57) 58),(R u58 (R (R (R Z2968 u26 26) u50 50) u57 57) 58)⟩⟩,⟨⟨Z385,Z4812,Z385,Z385⟩,⟨(R u32 Z1432 32),Z5448,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,Z6362,Z2227,Z2227⟩,⟨Z3167,Z7387,Z3167,Z3167⟩⟩,⟨⟨Z650,Z5014,Z650,Z650⟩,⟨(R u96 Z1643 96),Z5668,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6713,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3427,Z7556,Z3427,Z3427⟩⟩,⟨⟨(R Z932 u81 81),Z5146,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1847,Z5812,Z1847,Z1847⟩,⟨Z2645,(R Z6927 u118 118),Z2645,Z2645⟩,Z3644⟩⟩,⟨⟨⟨Z285,Z3878,Z285,Z285⟩,⟨(R u32 Z1218 32),Z5336,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6150 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3035,Z7152,Z3035,Z3035⟩⟩,⟨⟨Z522,Z4874,Z522,Z522⟩,⟨Z1482,(R Z5511 u26 26),Z1482,Z1482⟩,⟨(R u48 Z2259 48),Z6422,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3260,(R Z7418 u118 118),Z3260,Z3260⟩⟩,⟨⟨Z707,Z5052,Z707,Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5696,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2432 112),Z6773,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R Z7613 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5198,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1870,Z5869,Z1870,Z1870⟩,⟨Z2676,Z6962,Z2676,Z2676⟩,Z3699⟩⟩,⟨⟨⟨Z308,Z4512,Z308,Z308⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5365,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u10 Z2143 10),Z6268,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3087,Z7305,Z3087,Z3087⟩⟩,⟨⟨(R Z563 u67 67),Z4931,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1535 32),Z5585,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u37 Z2306 37),(R Z6552 u118 118),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3323,Z7472,Z3323,Z3323⟩⟩,⟨⟨Z749,Z5071,Z749,Z749⟩,⟨Z1759,Z5731,Z1759,Z1759⟩,⟨(R u112 Z2478 112),Z6811,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3514,Z7752,Z3514,Z3514⟩⟩,⟨⟨Z1025,(R Z5239 u26 26),Z1025,Z1025⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R Z2755 u50 50),Z7016,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,(R Z5244 u26 26),Z1037,Z1037⟩,⟨(R u37 Z1931 37),Z6002,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u119 Z2822 119),(R Z7029 u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z316,Z4735,Z316,Z316⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5372,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2164,Z6285,Z2164,Z2164⟩,⟨(R Z3104 u122 122),Z7314,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u10 Z580 10),(R Z4939 u26 26),(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u96 Z1556 96),(R Z5593 u26 26),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2315 37),Z6574,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3328,(R Z7481 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z768,Z5084,Z768,Z768⟩,⟨Z1765,Z5744,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z6839,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3533,(R Z7761 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3832,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1122 85),Z5263,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1990 37),Z6050,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2866,Z7075,Z2866,Z2866⟩⟩,⟨⟨Z354,Z4774,Z354,Z354⟩,⟨(R Z1407 u89 89),Z5410,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2208,Z6326,Z2208,Z2208⟩,⟨Z3144,Z7361,Z3144,Z3144⟩⟩,⟨⟨Z632,(R Z4986 u26 26),Z632,Z632⟩,⟨(R u96 Z1601 96),(R Z5636 u26 26),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6650,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3390,Z7532,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z905 u17 17) u26 26) u50 50),Z5128,(R (R (R Z905 u17 17) u26 26) u50 50),(R (R (R Z905 u17 17) u26 26) u50 50)⟩,⟨Z1820,Z5783,Z1820,Z1820⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6888,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3617,Z7832,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3866,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1188 85),Z5304,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2061 112),Z6110,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,Z7105,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z443 65),(R Z4831 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1450 96),Z5470,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2235,Z6380,Z2235,Z2235⟩,⟨(R (R Z3210 u118 118) u122 122),Z7401,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z663,Z5026,Z663,Z663⟩,⟨(R u96 Z1648 96),Z5677,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6732,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,Z7590,Z3437,Z3437⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5177,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1853,Z5846,Z1853,Z1853⟩,⟨(R (R Z2651 u50 50) u51 51),Z6939,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3660⟩⟩,⟨⟨⟨Z291,Z3885,Z291,Z291⟩,⟨(R u96 Z1235 96),(R Z5344 u26 26),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2113,Z6168,Z2113,Z2113⟩,⟨Z3047,Z7161,Z3047,Z3047⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4904,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1502,Z5529,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z6432 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7447,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,(R Z5060 u26 26),Z724,Z724⟩,⟨(R (R Z1734 u2 2) u33 33),Z5705,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2437 112),Z6787,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,Z7622,Z3488,Z3488⟩⟩,⟨⟨Z993,Z5213,Z993,Z993⟩,⟨(R u37 Z1880 37),Z5926,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u49 Z2686 49),Z6970,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,Z5250,Z1041,Z1041⟩,⟨Z1943,(R Z6010 u118 118),Z1943,Z1943⟩,⟨(R u119 Z2833 119),Z7054,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z323 u3 3),Z4746,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u25 Z1371 25),Z5377,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6290,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3109,Z7322,Z3109,Z3109⟩⟩,⟨⟨(R Z612 u74 74),Z4947,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1560 96),(R Z5597 u26 26),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,(R Z6582 u118 118),Z2333,Z2333⟩,⟨Z3337,Z7492,Z3337,Z3337⟩⟩,⟨⟨Z774,Z5105,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5748,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6847,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3557,(R Z7777 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z185,Z3849,Z185,Z185⟩,⟨(R u85 Z1129 85),Z5267,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u119 Z2020 119),Z6074,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2892 u118 118),Z7085,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z375,Z4782,Z375,Z375⟩,⟨Z1411,Z5415,Z1411,Z1411⟩,⟨Z2217,Z6341,Z2217,Z2217⟩,⟨(R Z3153 u117 117),Z7368,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z639 u9 9),Z4993,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1606 96),(R Z5648 u26 26),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6668,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,Z7538,Z3397,Z3397⟩⟩,⟨⟨Z920,Z5137,Z920,Z920⟩,⟨Z1828,Z5787,Z1828,Z1828⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6896 u118 118),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3632⟩⟩,⟨⟨⟨Z256,Z3871,Z256,Z256⟩,⟨(R u119 Z1193 119),Z5310,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2070 112),Z6130,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7131,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z472 10),Z4843,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1457 96),Z5478,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2239,Z6396,Z2239,Z2239⟩,⟨Z3234,(R Z7406 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z669 u69 69),Z5042,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1652 96),Z5686,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6741,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3446,Z7596,Z3446,Z3446⟩⟩,⟨⟨Z967,Z5185,Z967,Z967⟩,⟨Z1860,Z5858,Z1860,Z1860⟩,⟨Z2669,Z6946,Z2669,Z2669⟩,Z3666⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4424 u26 26),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1242 96),Z5353,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2125,Z6242,Z2125,Z2125⟩,⟨Z3051,Z7293,Z3051,Z3051⟩⟩,⟨⟨Z548,Z4920,Z548,Z548⟩,⟨(R u85 Z1512 85),Z5547,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),Z6448,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7454,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z739,Z5064,Z739,Z739⟩,⟨Z1749,Z5713,Z1749,Z1749⟩,⟨(R u48 Z2471 48),Z6796,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,Z7734,Z3496,Z3496⟩⟩,⟨⟨Z1015,Z5224,Z1015,Z1015⟩,⟨(R u37 Z1887 37),Z5954,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2742,(R Z6996 u118 118),Z2742,Z2742⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3816,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5255,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6026,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7061,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z336,Z4757,Z336,Z336⟩,⟨Z1377,Z5387,Z1377,Z1377⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨Z3119,(R Z7327 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R Z617 u74 74),Z4965,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1576 32),(R Z5618 u26 26),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2343 u101 101),Z6598,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3357,Z7499,Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5118 u26 26),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,Z5758,Z1797,Z1797⟩,⟨(R u113 Z2512 113),(R Z6869 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3579,Z7786,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3856,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1173 u55 55),Z5280,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2038 48),Z6079,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2942 u89 89) u122 122),(R Z7090 u118 118),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z380,Z4789,Z380,Z380⟩,⟨(R u32 Z1420 32),(R Z5439 u26 26),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2224,Z6346,Z2224,Z2224⟩,⟨Z3158,Z7381,Z3158,Z3158⟩⟩,⟨⟨Z645,Z5001,Z645,Z645⟩,⟨(R u32 Z1629 32),Z5657,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R Z6686 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3418,Z7551,Z3418,Z3418⟩⟩,⟨⟨Z925,Z5143,Z925,Z925⟩,⟨Z1844,Z5807,Z1844,Z1844⟩,⟨(R u113 Z2616 113),Z6919,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3875,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1212 32),Z5320,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),Z6144,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3028,Z7138,Z3028,Z3028⟩⟩,⟨⟨Z512,Z4861,Z512,Z512⟩,⟨(R u25 Z1473 25),Z5499,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2247 48),Z6412,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3252 119),Z7414,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z695,Z5049,Z695,Z695⟩,⟨(R u96 Z1656 96),Z5693,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),Z6747,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,Z7603,Z3452,Z3452⟩⟩,⟨⟨(R Z984 u81 81),(R Z5195 u26 26),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1867,Z5866,Z1867,Z1867⟩,⟨Z2673,(R Z6954 u118 118),Z2673,Z2673⟩,Z3677⟩⟩,⟨⟨⟨Z300,(R Z4464 u26 26),Z300,Z300⟩,⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u26 26),Z5360,(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u26 26),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u26 26)⟩,⟨Z2134,Z6258,Z2134,Z2134⟩,⟨(R u58 Z3056 58),Z7300,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨(R Z559 u67 67),Z4926,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1523 32),Z5574,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z6546,Z2295,Z2295⟩,⟨Z3320,Z7460,Z3320,Z3320⟩⟩,⟨⟨Z743,Z5068,Z743,Z743⟩,⟨Z1754,Z5727,Z1754,Z1754⟩,⟨(R u112 Z2475 112),Z6804,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,Z7740,Z3505,Z3505⟩⟩,⟨⟨Z1021,(R Z5236 u26 26),Z1021,Z1021⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5970,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2749,(R Z7004 u118 118),Z2749,Z2749⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨Z160,Z3828,Z160,Z160⟩,⟨Z1113,Z5259,Z1113,Z1113⟩,⟨(R Z1976 u118 118),Z6042,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2853,Z7067,Z2853,Z2853⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4768,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1396,Z5395,Z1396,Z1396⟩,⟨Z2200,Z6314,Z2200,Z2200⟩,⟨(R Z3130 u57 57),Z7355,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z622,(R Z4981 u26 26),Z622,Z622⟩,⟨(R u32 Z1581 32),(R Z5624 u26 26),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2347 u101 101),(R Z6634 u118 118),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3378,Z7525,Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5123 u26 26),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1815 u67 67),Z5775,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2551 113),(R Z6877 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,Z7821,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 Z1181 119),Z5298,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2047 48),Z6094,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u58 (R (R (R Z2970 u26 26) u50 50) u57 57) 58),Z7098,(R u58 (R (R (R Z2970 u26 26) u50 50) u57 57) 58),(R u58 (R (R (R Z2970 u26 26) u50 50) u57 57) 58)⟩⟩,⟨⟨Z392,Z4821,Z392,Z392⟩,⟨(R u96 Z1440 96),Z5451,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,Z6366,Z2229,Z2229⟩,⟨(R u58 Z3175 58),(R Z7390 u118 118),(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨Z651,Z5015,Z651,Z651⟩,⟨(R u96 Z1644 96),Z5669,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6718,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3428,(R Z7559 u118 118),Z3428,Z3428⟩⟩,⟨⟨(R Z933 u81 81),Z5147,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1848,Z5814,Z1848,Z1848⟩,⟨Z2646,Z6932,Z2646,Z2646⟩,Z3647⟩⟩,⟨⟨⟨Z287,Z3879,Z287,Z287⟩,⟨(R u32 Z1219 32),Z5338,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6152 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3038,(R Z7153 u118 118),Z3038,Z3038⟩⟩,⟨⟨Z531,Z4878,Z531,Z531⟩,⟨(R u25 Z1485 25),(R Z5516 u26 26),(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2260 48),Z6424,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3264,Z7421,Z3264,Z3264⟩⟩,⟨⟨(R Z719 u74 74),Z5054,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2433 112),Z6779,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,Z7616,Z3460,Z3460⟩⟩,⟨⟨Z989,Z5202,Z989,Z989⟩,⟨(R u37 Z1873 37),Z5875,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2677,Z6964,Z2677,Z2677⟩,Z3701⟩⟩,⟨⟨⟨Z309,Z4596,Z309,Z309⟩,⟨(R (R Z1354 u74 74) u89 89),Z5368,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u58 Z2144 58),Z6270,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3088,Z7307,Z3088,Z3088⟩⟩,⟨⟨(R Z564 u67 67),Z4932,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1546 96),(R Z5589 u26 26),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,Z6562,Z2311,Z2311⟩,⟨Z3324,Z7473,Z3324,Z3324⟩⟩,⟨⟨Z761,Z5072,Z761,Z761⟩,⟨Z1760,Z5738,Z1760,Z1760⟩,⟨(R u112 Z2479 112),Z6812,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3515,Z7753,Z3515,Z3515⟩⟩,⟨⟨Z1029,(R Z5240 u26 26),Z1029,Z1029⟩,⟨(R u37 Z1925 37),Z5980,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R Z2756 u50 50),(R Z7017 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3793,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1038,(R Z5245 u26 26),Z1038,Z1038⟩,⟨(R u37 Z1932 37),Z6004,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R u119 Z2823 119),(R Z7030 u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z320,(R Z4738 u26 26),Z320,Z320⟩,⟨(R (R Z1359 u74 74) u122 122),Z5374,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2167,Z6286,Z2167,Z2167⟩,⟨Z3105,(R Z7315 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z590,Z4940,Z590,Z590⟩,⟨(R u96 Z1557 96),(R Z5594 u26 26),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6576,Z2327,Z2327⟩,⟨Z3331,(R Z7482 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z771,Z5093,Z771,Z771⟩,⟨Z1770,Z5745,Z1770,Z1770⟩,⟨(R u112 Z2484 112),Z6841,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3542,(R Z7762 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3842,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5264,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2002 u55 55),Z6062,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2872 119),(R Z7077 u118 118),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z365,Z4776,Z365,Z365⟩,⟨(R Z1408 u89 89),Z5411,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2209,Z6328,Z2209,Z2209⟩,⟨Z3147,Z7363,Z3147,Z3147⟩⟩,⟨⟨Z633,(R Z4988 u26 26),Z633,Z633⟩,⟨(R u96 Z1603 96),(R Z5637 u26 26),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),Z6652,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,Z7533,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5129,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z5784,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6891,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z7836 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3868,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5305,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2064 112),Z6114,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,Z7106,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),(R Z4832 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),Z5472,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,(R Z6382 u118 118),Z2236,Z2236⟩,⟨Z3211,Z7402,Z3211,Z3211⟩⟩,⟨⟨(R Z665 u69 69),Z5027,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1649 96),Z5679,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6734,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,Z7591,Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5178,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z5855,Z1854,Z1854⟩,⟨(R (R Z2652 u50 50) u51 51),Z6940,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3661⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,⟨(R u96 Z1236 96),(R Z5345 u26 26),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2115,Z6234,Z2115,Z2115⟩,⟨Z3048,(R Z7165 u118 118),Z3048,Z3048⟩⟩,⟨⟨Z541,Z4910,Z541,Z541⟩,⟨(R u85 Z1506 85),Z5537,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2275 112),Z6442,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7448 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z735,Z5061,Z735,Z735⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5706,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z6788 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3489,(R Z7625 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z999,Z5217,Z999,Z999⟩,⟨(R u37 Z1881 37),(R Z5934 u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u49 (R u37 Z2687 37) 49),Z6992,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z5252,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1950,(R Z6012 u118 118),Z1950,Z1950⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7055,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z326 u3 3),Z4750,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u25 Z1374 25),Z5380,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6292,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3113,Z7323,Z3113,Z3113⟩⟩,⟨⟨(R Z613 u74 74),Z4948,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1561 96),(R Z5601 u26 26),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,(R Z6584 u118 118),Z2334,Z2334⟩,⟨Z3339,Z7494,Z3339,Z3339⟩⟩,⟨⟨Z775,(R Z5115 u26 26),Z775,Z775⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5750,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z6850,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3559,Z7780,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z186,Z3852,Z186,Z186⟩,⟨(R Z1147 u118 118),Z5272,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u119 Z2022 119),Z6076,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2930 113),Z7086,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z377,Z4783,Z377,Z377⟩,⟨(R Z1412 u89 89),Z5416,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2218,Z6342,Z2218,Z2218⟩,⟨(R Z3155 u117 117),Z7369,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z640 u9 9),Z4994,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1608 96),(R Z5649 u26 26),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),Z6672,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,Z7546,Z3399,Z3399⟩⟩,⟨⟨Z921,Z5138,Z921,Z921⟩,⟨Z1834,Z5796,Z1834,Z1834⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6899,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3633⟩⟩,⟨⟨⟨Z261,Z3872,Z261,Z261⟩,⟨(R u119 Z1194 119),Z5312,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2071 112),Z6132,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7132 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26),Z4846,(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26),(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26)⟩,⟨(R u96 Z1458 96),Z5479,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2240,Z6398,Z2240,Z2240⟩,⟨(R Z3235 u55 55),Z7409,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z670 u69 69),Z5044,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1653 96),Z5689,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2409 48),Z6742,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3447,Z7598,Z3447,Z3447⟩⟩,⟨⟨Z971,Z5186,Z971,Z971⟩,⟨Z1864,Z5860,Z1864,Z1864⟩,⟨Z2670,Z6949,Z2670,Z2670⟩,Z3668⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4444 u26 26),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1244 96),Z5355,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2130,Z6244,Z2130,Z2130⟩,⟨Z3052,Z7294,Z3052,Z3052⟩⟩,⟨⟨Z551,Z4921,Z551,Z551⟩,⟨(R Z1515 u89 89),Z5548,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),Z6534,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3317,Z7455,Z3317,Z3317⟩⟩,⟨⟨Z740,Z5065,Z740,Z740⟩,⟨Z1750,Z5714,Z1750,Z1750⟩,⟨(R u112 Z2472 112),Z6797,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3498,Z7735,Z3498,Z3498⟩⟩,⟨⟨Z1017,Z5230,Z1017,Z1017⟩,⟨(R u37 Z1891 37),Z5956,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2743,Z6999,Z2743,Z2743⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5256,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1973 u101 101) u118 118),Z6028,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7062,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z346,Z4758,Z346,Z346⟩,⟨Z1380,Z5388,Z1380,Z1380⟩,⟨Z2191,Z6300,Z2191,Z2191⟩,⟨Z3120,Z7330,Z3120,Z3120⟩⟩,⟨⟨Z618,Z4969,Z618,Z618⟩,⟨(R u32 Z1578 32),(R Z5621 u26 26),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨Z3359,Z7500,Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5119 u26 26),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1812,Z5764,Z1812,Z1812⟩,⟨(R u113 Z2513 113),Z6872,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R Z7790 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3857,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1175 85),Z5287,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2039 48),Z6080,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u58 Z2958 58),Z7093,(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z382,Z4795,Z382,Z382⟩,⟨(R u32 Z1430 32),(R Z5441 u26 26),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2225,Z6348,Z2225,Z2225⟩,⟨(R u58 Z3163 58),Z7382,(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨Z647,Z5003,Z647,Z647⟩,⟨(R u32 Z1631 32),Z5658,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2385 112),(R Z6688 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3420,(R Z7552 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z926,Z5144,Z926,Z926⟩,⟨Z1845,Z5809,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6922,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3876,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1215 32),Z5323,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨Z3031,(R Z7140 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z518,Z4871,Z518,Z518⟩,⟨Z1476,Z5501,Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z6414,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3255 119),Z7416,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z705,Z5050,Z705,Z705⟩,⟨(R u96 Z1657 96),Z5694,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),Z6764,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,Z7604,Z3454,Z3454⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5196,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1868,Z5867,Z1868,Z1868⟩,⟨Z2674,Z6957,Z2674,Z2674⟩,Z3680⟩⟩,⟨⟨⟨Z302,Z4492,Z302,Z302⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u26 26) u57 57),Z5362,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u26 26) u57 57),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u26 26) u57 57)⟩,⟨Z2135,Z6260,Z2135,Z2135⟩,⟨(R u58 Z3068 58),Z7301,(R u58 Z3068 58),(R u58 Z3068 58)⟩⟩,⟨⟨(R Z560 u67 67),Z4927,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1533 32),Z5576,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2300 37),Z6548,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3321,Z7468,Z3321,Z3321⟩⟩,⟨⟨Z747,Z5069,Z747,Z747⟩,⟨Z1755,Z5729,Z1755,Z1755⟩,⟨(R u112 Z2476 112),Z6808,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3506,Z7748,Z3506,Z3506⟩⟩,⟨⟨Z1023,(R Z5237 u26 26),Z1023,Z1023⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5972,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2750,Z7007,Z2750,Z2750⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨Z161,Z3829,Z161,Z161⟩,⟨Z1114,Z5260,Z1114,Z1114⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨Z2856,Z7068,Z2856,Z2856⟩⟩,⟨⟨(R Z350 u69 69),(R Z4771 u26 26),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1404,Z5404,Z1404,Z1404⟩,⟨Z2203,Z6316,Z2203,Z2203⟩,⟨(R Z3131 u57 57),Z7356,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z626,(R Z4983 u26 26),Z626,Z626⟩,⟨(R u32 Z1582 32),(R Z5625 u26 26),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z6636 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3384,(R Z7526 u118 118),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5124 u26 26),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1817 u67 67),Z5776,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2552 113),Z6883,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3614,Z7822,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1185 85),Z5300,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),Z6098,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u58 (R (R (R Z2971 u26 26) u50 50) u57 57) 58),Z7100,(R u58 (R (R (R Z2971 u26 26) u50 50) u57 57) 58),(R u58 (R (R (R Z2971 u26 26) u50 50) u57 57) 58)⟩⟩,⟨⟨Z403,(R Z4826 u26 26),Z403,Z403⟩,⟨(R u96 Z1444 96),Z5453,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨(R u58 Z3176 58),(R Z7391 u118 118),(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z656,Z5016,Z656,Z656⟩,⟨(R u96 Z1645 96),Z5671,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6721,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3430,(R Z7560 u118 118),Z3430,Z3430⟩⟩,⟨⟨(R Z934 u81 81),Z5156,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1850,Z5832,Z1850,Z1850⟩,⟨Z2647,Z6933,Z2647,Z2647⟩,Z3649⟩⟩,⟨⟨⟨Z288,Z3880,Z288,Z288⟩,⟨(R u32 Z1221 32),Z5339,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6162,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7156,Z3041,Z3041⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4888,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1490 u21 21),(R Z5519 u26 26),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2261 48),Z6426,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7422,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z720 u74 74),Z5057,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5702,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2434 112),Z6780,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,Z7617,Z3464,Z3464⟩⟩,⟨⟨Z990,Z5203,Z990,Z990⟩,⟨(R u37 Z1874 37),Z5883,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2678,Z6965,Z2678,Z2678⟩,Z3703⟩⟩,⟨⟨⟨Z310,Z4624,Z310,Z310⟩,⟨(R (R Z1355 u89 89) u122 122),Z5369,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u10 Z2145 10),Z6272,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R Z3099 u122 122),Z7310,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z565,Z4934,Z565,Z565⟩,⟨(R u96 Z1547 96),(R Z5590 u26 26),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2312 37),Z6564,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3325,(R Z7474 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z764,(R Z5075 u26 26),Z764,Z764⟩,⟨Z1761,Z5741,Z1761,Z1761⟩,⟨(R u112 Z2480 112),(R Z6813 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3528,(R Z7754 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z1031,(R Z5241 u26 26),Z1031,Z1031⟩,⟨(R u37 Z1927 37),Z5990,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R Z2757 u50 50),Z7020,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33778 ok33778)
