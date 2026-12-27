import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s41927 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3539291) (lf 1107963581578444814) (lf 548875)) (node (lf 16174686383) (lf 981883685752750132) (lf 9224317900536851087428) (lf 16174686383)) (node (lf 5436465169) (lf 9150539918246993887276) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 1157560359734657128) (lf 16443662547) (lf 16443662547))) (node (node (lf 43433863553039) (lf 3539327) (lf 127550597431316) (lf 43433863553039)) (node (lf 16711622825) (lf 1144026463994478659) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 8855364999165921312826) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854496202495295672) (lf 135249057988616) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 963870386419859607) (lf 1134990677303123992) (lf 13288128550) (lf 963870386419859607)) (node (lf 96718788214909369626001440) (lf 6715398548333900709904) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356819) (lf 88520081571852) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227907) (lf 9076473701182937939980) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 1116985074618228776) (lf 1107994367903711268) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 9297978755151535980574) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105561) (lf 16375881844) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 7305586271203111387150) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3211625) (lf 409620) (lf 40134926016521)) (node (lf 64324987412517) (lf 1080963977066709046) (lf 1126008766681940038) (lf 64324987412517)) (node (lf 16174948497) (lf 8855274920576303972398) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461525) (lf 7748263089678137262088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854093) (lf 774698305241579536) (lf 891795194289356822) (lf 26939175854093)) (node (lf 1548349) (lf 1117009266760155220) (lf 1548349) (lf 1548349)) (node (lf 122609976631495) (lf 9298113888429124780108) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578660539) (lf 1098953083654029320) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1286173) (lf 954852741669879836) (lf 127556503011396) (lf 1286173)) (node (lf 9445588753034933305504) (lf 6420223625954293252120) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 1044923633766301710) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 1044912086343516172) (lf 3326217) (lf 3326217))) (node (node (lf 3959791627) (lf 927836086473351212) (lf 7248166950) (lf 3959791627)) (node (lf 128107668906121) (lf 6862963506918730334248) (lf 128107668906121) (lf 128107668906121)) (node (lf 134155989721284) (lf 141303753916452) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391803) (lf 135249460641806) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3178869) (lf 134148203511828) (lf 1138699)) (node (lf 30239992635415) (lf 981886984287633466) (lf 30239992635415) (lf 30239992635415)) (node (lf 981902380739747986) (lf 8043600170231632674868) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684415537855774774) (lf 675614712372822024) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 6493974569610265067656) (lf 1080953530431176720) (lf 1098960780235522070) (lf 6493974569610265067656)) (node (lf 12685058205) (lf 1117024659922944112) (lf 12685058205) (lf 12685058205)) (node (lf 1777753) (lf 9372026973210245202010) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 9002902895471056437256) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014031999119) (lf 837756396606275614) (lf 15570141288) (lf 105014031999119)) (node (lf 125907571875973) (lf 9372026936926361485336) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523604055) (lf 141302814277652) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 882782500026875916) (lf 3277079) (lf 3277079))) (node (node (lf 103365905588364) (lf 810743594935025710) (lf 1108013059601661990) (lf 103365905588364)) (node (lf 128656686547082) (lf 7379508371979579588652) (lf 128656686547082) (lf 128656686547082)) (node (lf 1117024664621449416) (lf 135247849472033) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162439) (lf 1044913185855160334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112709673787525) (lf 3244411) (lf 134148203626516) (lf 112709673787525)) (node (lf 3825655833) (lf 1080973869248479299) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 9150512902146787754038) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950812216) (lf 7231799291609604079624) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47830836387863) (lf 819744752580083736) (lf 9076843001849941131286) (lf 47830836387863)) (node (lf 8523341855) (lf 9371648630159615164432) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 882794046778015752) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 639588116256112652) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 774711499381112872) (lf 115454224252964) (lf 1319057)) (node (lf 118211393167559) (lf 9371783744745506291740) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 2105380) (lf 778329) (lf 778329)) (node (lf 3440927) (lf 675618010907705358) (lf 3440927) (lf 3440927))) (node (node (lf 104465417232526) (lf 1080959575597277230) (lf 1108000964973576242) (lf 104465417232526)) (node (lf 990906280989720716) (lf 7600896322462261133356) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7583948847) (lf 945864782056669254) (lf 7583948847) (lf 7583948847)) (node (lf 3539279) (lf 9076680867865308987406) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 82465788182548) (lf 1335429)) (node (lf 11879653521) (lf 1135006073083625524) (lf 1098986069003436100) (lf 11879653521)) (node (lf 7583965257) (lf 9371909854331165917228) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 141304022384748) (lf 2007157) (lf 2007157))) (node (node (lf 96217938927759) (lf 98966985793588) (lf 10066624534) (lf 96217938927759)) (node (lf 4094124083) (lf 1080977171206242382) (lf 4094124083) (lf 4094124083)) (node (lf 52232641372183) (lf 8855419042361449857082) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 882780298319003656) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31337759301653) (lf 756694358065217564) (lf 16509747238) (lf 31337759301653)) (node (lf 1564833) (lf 9371783738148436525072) (lf 1564833) (lf 1564833)) (node (lf 1810525) (lf 1157552656979132428) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 107761535320076) (lf 3293443) (lf 3293443))) (node (node (lf 89464347826477860678582280) (lf 783720904101576748) (lf 1098993765584617508) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 9297996769550045495326) (lf 128106595147973) (lf 128106595147973)) (node (lf 9445732885817342951584) (lf 16778535034) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244331) (lf 9002686725987477143566) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188989886728962057) (lf 3244397) (lf 15570108436) (lf 1188989886728962057)) (node (lf 93091568025198314593337364) (lf 1144014371850010678) (lf 9076843034835289964626) (lf 93091568025198314593337364)) (node (lf 12470404365078758056002) (lf 8855337970971087274030) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9298276040563618513076) (lf 5534662808028219293704) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361882121) (lf 810727102260609040) (lf 1107967979624366102) (lf 44531361882121)) (node (lf 8389107771) (lf 981902377450422358) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 9371909873022863589454) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034554964132026) (lf 945830694041829384) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 85837127663781805736230924) (lf 1116982328255512604) (lf 137452107808836) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 7895963151853741735960) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 1098966829294845966) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 1125976880844144652) (lf 3244303) (lf 3244303))) (node (node (lf 163831125213194) (lf 963864884029186092) (lf 945863679390810150) (lf 163831125213194)) (node (lf 8560262138234951729288) (lf 9371765736944066543656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 107762944606246) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 882783596853886990) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597722763) (lf 3211639) (lf 107756703236116) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 1116994973108994106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 9150422829054728552500) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 74770146295816) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252833928) (lf 1134986279256612880) (lf 8560172038198548529174) (lf 7674638256168252833928)) (node (lf 16980091037) (lf 1144046257687216240) (lf 16980091037) (lf 16980091037)) (node (lf 5973401625) (lf 9372081032898448162936) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 945830695786921992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999887088878010510) (lf 927828389891956766) (lf 16509747308) (lf 999887088878010510)) (node (lf 125908377182341) (lf 8855148809891132719132) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523603999) (lf 135248588226580) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 891789699281633292) (lf 3424537) (lf 3424537))) (node (node (lf 3288719399) (lf 900815593925050414) (lf 945863679390810162) (lf 3288719399)) (node (lf 59929625468997) (lf 7896017206044386557996) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117024664621220008) (lf 891820489163980868) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3293511) (lf 1125977980355788814) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112710479093893) (lf 3391869) (lf 1044942872669356052) (lf 112710479093893)) (node (lf 8120639541) (lf 1144024267454660680) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 9298140897932261146678) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 9002686722688942260232) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1252047979033116695) (lf 918823944382414872) (lf 311332) (lf 1252047979033116695)) (node (lf 17114325179) (lf 6420223621556246741008) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 945844441561317384) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 639588120148426764) (lf 1056895) (lf 1056895))) (node (node (lf 160532187643941) (lf 837761900606865448) (lf 135247849472036) (lf 160532187643941)) (node (lf 14362984647) (lf 9372026939125384740892) (lf 14362984647) (lf 14362984647)) (node (lf 1056861) (lf 2105394) (lf 1056861) (lf 1056861)) (node (lf 3178789) (lf 78068681179150) (lf 3178789) (lf 3178789))) (node (node (lf 3288719401) (lf 1135002771931029550) (lf 134148204101682) (lf 3288719401)) (node (lf 14027448519) (lf 9150422824656682041388) (lf 14027448519) (lf 14027448519)) (node (lf 201218144714798) (lf 108862456561734) (lf 201218144714798) (lf 201218144714798)) (node (lf 3293523) (lf 9002902898769591320590) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 89070240874628) (lf 3539297) (lf 891795194289242132) (lf 89070240874628)) (node (lf 32439284441139) (lf 837769597188259894) (lf 8560235114981610897478) (lf 32439284441139)) (node (lf 14027448521) (lf 9372026947921477763116) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 1157562559697469558) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 116559171977283) (lf 108861718052886) (lf 113811198828687)) (node (lf 8254873651) (lf 1135020366734786638) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215151126) (lf 9298276008120105762874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702429936633724986) (lf 1098953083654012936) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 84628054252200188107194376) (lf 810737553593761820) (lf 14093533234) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 9298059812248247402512) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 9530515470) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 9396125708) (lf 3416479) (lf 3416479))) (node (node (lf 101166882300040) (lf 819749701120606252) (lf 1126027458379579428) (lf 101166882300040)) (node (lf 119310502125705) (lf 8855419026968287068190) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876131) (lf 10804936740) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 9529769998) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110511187435657) (lf 3244399) (lf 16778215444) (lf 110511187435657)) (node (lf 134153036562613) (lf 918836589504331834) (lf 1126015363751706706) (lf 134153036562613)) (node (lf 120410953392339) (lf 9371909855430677545006) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040562678857908) (lf 639585917232857096) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 79724190736521) (lf 900809545336029200) (lf 945838390623125526) (lf 79724190736521)) (node (lf 4094009373) (lf 1135024764781297750) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068439) (lf 9372026966613175435342) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732084845) (lf 7748515291257270468616) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990895282853224588) (lf 756694358199435294) (lf 134153707094086) (lf 990895282853224588)) (node (lf 1459208065542299714) (lf 7379481339386699038744) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16980353181) (lf 1318932) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 882782497342373900) (lf 3440913) (lf 3440913))) (node (node (lf 4094009381) (lf 1080958476085649452) (lf 945864778902454310) (lf 4094009381)) (node (lf 15772278989) (lf 9372026945722454507560) (lf 15772278989) (lf 15772278989)) (node (lf 1621361843598065704) (lf 141302814277670) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522881) (lf 78072573624334) (lf 3522881) (lf 3522881)))) (node (node (node (lf 15944059559947) (lf 3408249) (lf 7248068628) (lf 15944059559947)) (node (lf 104465954168982) (lf 1144016570873266234) (lf 104465954168982) (lf 104465954168982)) (node (lf 46734814781461) (lf 9372026952319524274228) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371822262) (lf 1044909887320129544) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 46731190542357) (lf 734173610880778264) (lf 8560181045397803286550) (lf 46731190542357)) (node (lf 4228341807) (lf 1144050653250650179) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 725157614459142152) (lf 8120901705) (lf 8120901705)) (node (lf 8523833463) (lf 1044909887589253128) (lf 8523833463) (lf 8523833463))) (node (node (lf 1318945) (lf 1080953531370700830) (lf 107756703236132) (lf 1318945)) (node (lf 1026937276696404100) (lf 6862963500321660567580) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14967070879) (lf 141297311383574) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 945832894810177548) (lf 3375389) (lf 3375389))) (node (node (lf 385063) (lf 927837191689322542) (lf 945864778902454322) (lf 385063)) (node (lf 100344827939109294114897932) (lf 9297969755648862617644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1157552660737228868) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457353) (lf 1044913185855258638) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7526974222789667537028) (lf 3506557) (lf 945864778902454292) (lf 7526974222789667537028)) (node (lf 12416639157) (lf 963882481382768716) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716114) (lf 9372080996614564446262) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775325369) (lf 9127116808) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100615985504407) (lf 963859940656201752) (lf 14093533220) (lf 100615985504407)) (node (lf 12819226783) (lf 7379472327789397770256) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195859) (lf 88519813726216) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105599) (lf 76969169551372) (lf 2105599) (lf 2105599))) (node (node (lf 161631296618535) (lf 918826693899681832) (lf 107759387836452) (lf 161631296618535)) (node (lf 57729259987013) (lf 6641602572536254922782) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 13288611910) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 1044913185855012878) (lf 3309861) (lf 3309861))) (node (node (lf 3288702993) (lf 837768497676632116) (lf 891820485607211076) (lf 3288702993)) (node (lf 13893165199) (lf 7896107278036934131756) (lf 13893165199) (lf 13893165199)) (node (lf 111225898279994892218925104) (lf 1044950573076250706) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3424597) (lf 945833994321805326) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 107761535877253) (lf 3260771) (lf 1107967979624251412) (lf 107761535877253)) (node (lf 168229171806259) (lf 927841584031490102) (lf 1044943972449714246) (lf 168229171806259)) (node (lf 16174948557) (lf 7896026214343152943150) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 630578717172793352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837191354318991) (lf 734172510832263184) (lf 135249997512726) (lf 927837191354318991)) (node (lf 137451705696443) (lf 963886879429279828) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748119) (lf 8855365006862502707272) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 882780298319020040) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 972865490711134344) (lf 900809546141335580) (lf 16509747250) (lf 972865490711134344)) (node (lf 2105529) (lf 7379400274593406222360) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 78073982926862) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 76969169682444) (lf 3547567) (lf 3547567))) (node (node (lf 1044936280432255112) (lf 900814488306475052) (lf 107756703334438) (lf 1044936280432255112)) (node (lf 128107668906181) (lf 9372026940224896368670) (lf 128107668906181) (lf 128107668906181)) (node (lf 133056612303010) (lf 141302814277668) (lf 133056612303010) (lf 133056612303010)) (node (lf 3326259) (lf 115458251046926) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900803498022609028) (lf 3441009) (lf 108856349065236) (lf 900803498022609028)) (node (lf 1499191) (lf 954865386523361338) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 9372080992216517935150) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 639585921125171208) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059465) (lf 954842291477438480) (lf 882787994900512790) (lf 114908697059465)) (node (lf 12685107373) (lf 1135026963804553306) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571222) (lf 9372026969911710318676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 9224254817156718952456) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551960966121102950414) (lf 783713201077731358) (lf 14093746258) (lf 10551960966121102950414)) (node (lf 125907840344261) (lf 7896026202248525037592) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 8657354772) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 1098955282677383180) (lf 3277077) (lf 3277077))) (node (node (lf 59926403915789) (lf 1135001672419401772) (lf 1098993765584617510) (lf 59926403915789)) (node (lf 15772377295) (lf 8855220876281263800364) (lf 15772377295) (lf 15772377295)) (node (lf 136905372803273) (lf 141301337702450) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227973) (lf 78068681326606) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217707533) (lf 3506553) (lf 108856349179924) (lf 42334217707533)) (node (lf 135252682399894) (lf 954873083104755784) (lf 135252682399894) (lf 135252682399894)) (node (lf 102762089264516544363790356) (lf 7896107283534492270646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 1125974681820758024) (lf 2039929) (lf 2039929))) (node (node (lf 1243039680132481045) (lf 783715955561054232) (lf 8560235088593331830806) (lf 1243039680132481045)) (node (lf 4228309023) (lf 6420151563962208682000) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 88519813136392) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 9224479997138087886856) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270353) (lf 1134993975838007326) (lf 134148203528228) (lf 270353)) (node (lf 12027664488512367419458) (lf 9371720694350722990108) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587343) (lf 1157560354231730198) (lf 17114587343) (lf 17114587343)) (node (lf 3490077) (lf 9076842996352382992396) (lf 3490077) (lf 3490077))) (node (node (lf 104465417232526) (lf 963865988708352046) (lf 1107994367903711282) (lf 104465417232526)) (node (lf 13758931085) (lf 8855256905078282829868) (lf 13758931085) (lf 13758931085)) (node (lf 1639371844329504812) (lf 1157559257807093828) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3457357) (lf 7305793436785970806798) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7527046286980976582788) (lf 3408255) (lf 1126008766681628692) (lf 7527046286980976582788)) (node (lf 12416622761) (lf 1117004868713644108) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9371846811632964010042) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 115457848393736) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782210711) (lf 1080947480969371672) (lf 16509747236) (lf 118209782210711)) (node (lf 516145) (lf 8855211853688846254096) (lf 516145) (lf 516145)) (node (lf 14832853203) (lf 1125988426656464904) (lf 14832853203) (lf 14832853203)) (node (lf 3162371) (lf 1098955282677137420) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 981877088682983464) (lf 945864778902454308) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 8855220868584682405918) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810641) (lf 15570575464) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 82472901722126) (lf 3227943) (lf 3227943))) (node (node (lf 7583703057) (lf 918833285130903604) (lf 8560235113882099269700) (lf 7583703057)) (node (lf 1712209) (lf 9371864818334892130348) (lf 1712209) (lf 1712209)) (node (lf 140753663295664) (lf 1157560358258262098) (lf 140753663295664) (lf 140753663295664)) (node (lf 3539287) (lf 1044913186124136462) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 17314627594) (lf 3318163) (lf 9076897040647423164430) (lf 17314627594)) (node (lf 11879686313) (lf 1080962877555081268) (lf 1044942872938086468) (lf 11879686313)) (node (lf 5436448841) (lf 9298113870836938735660) (lf 5436448841) (lf 5436448841)) (node (lf 16846348531) (lf 1157562558757945448) (lf 16846348531) (lf 16846348531))) (node (node (lf 43433863667727) (lf 92369916026920) (lf 1099005860212703252) (lf 43433863667727)) (node (lf 16711622809) (lf 954876381639639118) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 9298086856935755857978) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 137448081276936) (lf 2056315) (lf 2056315))) (node (node (lf 963870386419851410) (lf 1144003925751349272) (lf 14093533222) (lf 963870386419851410)) (node (lf 1564861) (lf 7379481334988652527632) (lf 1564861) (lf 1564861)) (node (lf 16846151899) (lf 141296639705100) (lf 16846151899) (lf 16846151899)) (node (lf 3252619) (lf 9395535884) (lf 3252619) (lf 3252619))) (node (node (lf 26940786647049) (lf 1134999476013858856) (lf 1126008766681628708) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 9371765731446508404766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777825) (lf 17248977012) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 7748308128972945932302) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3309929) (lf 13153894420) (lf 40134926082057)) (node (lf 64324987412501) (lf 1080963973643788342) (lf 9224480031222948347974) (lf 64324987412501)) (node (lf 8855378520966094717072) (lf 9297996778346138517550) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 8559919828922833928200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 783715955024183312) (lf 945838390623109142) (lf 44531361898509)) (node (lf 4094124085) (lf 1135023665269669972) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068499) (lf 9372026965513663807564) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134042) (lf 1107960283042988040) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10478020867438799912972) (lf 963859940924637212) (lf 13154222148) (lf 10478020867438799912972)) (node (lf 565315) (lf 6641584554839210524696) (lf 565315) (lf 565315)) (node (lf 16980353243) (lf 1157552657113350158) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 76973061996556) (lf 3178765) (lf 3178765))) (node (node (lf 3959808011) (lf 954857689941966892) (lf 134148203626534) (lf 3959808011)) (node (lf 8560262142083443769540) (lf 7379481348182792060968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 137449758998564) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 137448483930126) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006739467) (lf 3277173) (lf 135247849357332) (lf 1006739467)) (node (lf 65424633258023) (lf 981886979388497978) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089988771796639890) (lf 9371765743541136310324) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672243) (lf 9126969352) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674566190327676371080) (lf 1080943082922860560) (lf 1107967979624480790) (lf 7674566190327676371080)) (node (lf 16980091061) (lf 1117024657037197379) (lf 16980091061) (lf 16980091061)) (node (lf 5973401685) (lf 9372081016405773746266) (lf 5973401685) (lf 5973401685)) (node (lf 139105067049149) (lf 9076689871766028861448) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606218043535) (lf 900809546275553310) (lf 134155988795496) (lf 122606218043535)) (node (lf 125908377247941) (lf 9372080980121890029592) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 17247862804) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 9076680866765797359628) (lf 3326231) (lf 3326231))) (node (node (lf 12617883788) (lf 819750800632234030) (lf 134148204101670) (lf 12617883788)) (node (lf 128657491853450) (lf 7527082324569524437036) (lf 128657491853450) (lf 128657491853450)) (node (lf 1117024664621449384) (lf 135250735710258) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3211591) (lf 78072573640718) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95118293082253) (lf 3277179) (lf 135247849472020) (lf 95118293082253)) (node (lf 8120639543) (lf 1117002669690388552) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 9371873831031705026614) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445145505848) (lf 7305586267904576503816) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447000599) (lf 837759151089598488) (lf 1098960780235997206) (lf 47832447000599)) (node (lf 12819325111) (lf 7379409277394614468624) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 1157532865501102088) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 7231763265011608305676) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29140078370853) (lf 783718705078321192) (lf 127550328553508) (lf 29140078370853)) (node (lf 117661570236615) (lf 7822338307344378200092) (lf 117661570236615) (lf 117661570236615)) (node (lf 778321) (lf 1318950) (lf 778321) (lf 778321)) (node (lf 3473695) (lf 9529622542) (lf 3473695) (lf 3473695))) (node (node (lf 12752117902) (lf 1116988376039227438) (lf 1126015363751493682) (lf 12752117902)) (node (lf 1695823) (lf 7822257251347178405932) (lf 1695823) (lf 1695823)) (node (lf 8523472943) (lf 1157540566243360838) (lf 8523472943) (lf 8523472943)) (node (lf 3162451) (lf 9224254820455253835790) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 82465922400276) (lf 1204363)) (node (lf 16174686377) (lf 1135006070465912884) (lf 1107993268392394820) (lf 16174686377)) (node (lf 5436416017) (lf 8855419034664868462636) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 1108019659557224564) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113810124972175) (lf 100066497421366) (lf 10066640918) (lf 113810124972175)) (node (lf 8254890043) (lf 1080977167783411779) (lf 8254890043) (lf 8254890043)) (node (lf 65426780905495) (lf 9150666026733141884986) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 891787497707962376) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054144109948558278664) (lf 774708756574732316) (lf 16778215462) (lf 84628054144109948558278664)) (node (lf 2105535) (lf 7600959357463881646096) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 141296640294924) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 108861046964236) (lf 3318163) (lf 3318163))) (node (node (lf 89464347826477860678565896) (lf 783720897659125804) (lf 1126015363751493668) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 9371783745845017919518) (lf 110514274869385) (lf 110514274869385)) (node (lf 2900034) (lf 17249026170) (lf 2900034) (lf 2900034)) (node (lf 3260715) (lf 9076473702282449567758) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92919001325701) (lf 3342701) (lf 884756) (lf 92919001325701)) (node (lf 93091568025198314593222676) (lf 1144014369366499382) (lf 9224416987425234813010) (lf 93091568025198314593222676)) (node (lf 1522263958689046594) (lf 9298077843139431333934) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9298276040563618382004) (lf 78074452492296) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82209907429036952849072140) (lf 819744752043212816) (lf 1125982378402283542) (lf 82209907429036952849072140)) (node (lf 4094074925) (lf 1080981569252753494) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164759) (lf 9298140911126400680014) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298289549712696230074) (lf 1044909887320375304) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 120957017759884) (lf 1134996726765027356) (lf 115462009143366) (lf 120957017759884)) (node (lf 46734412161093) (lf 6641602569237720039448) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 1157559254183215118) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 1044912086343532556) (lf 3293455) (lf 3293455))) (node (node (lf 163831125229578) (lf 981879287706239020) (lf 1044942872669356070) (lf 163831125229578)) (node (lf 8560262142083443769480) (lf 7600959370658021179432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 108862456250406) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 891790796242845710) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155211) (lf 3252619) (lf 108856349081620) (lf 1155211)) (node (lf 93696104730989123407757334) (lf 1116994970222878778) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610195) (lf 9371783757939645825076) (lf 64327403610195) (lf 64327403610195)) (node (lf 135805995245751) (lf 882780298318872584) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14161207443) (lf 1144003925214478352) (lf 9002893895968383074326) (lf 14161207443)) (node (lf 9298010295745849426076) (lf 1144046255204073539) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973385289) (lf 1319041) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 9002956938666584981512) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 999903581619609750) (lf 954852741804097566) (lf 16778215532) (lf 999903581619609750)) (node (lf 1026937276964864197) (lf 9297870667660967264284) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070935) (lf 141303753916436) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 9002902897670079692812) (lf 3473689) (lf 3473689))) (node (node (lf 3288719375) (lf 900815587818102830) (lf 1044942872669356082) (lf 3288719375)) (node (lf 59928551661581) (lf 8043591158634331406380) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056427) (lf 1157533969039278148) (lf 2056427) (lf 2056427)) (node (lf 3342663) (lf 882783596854001678) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112711552835717) (lf 3416479) (lf 107759387836436) (lf 112711552835717)) (node (lf 3825541145) (lf 1144024264971190339) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 9372026953419035902006) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 9076473698983914684424) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 87421443301523) (lf 927831143637172248) (lf 409636) (lf 87421443301523)) (node (lf 12819292335) (lf 6420241635954756255760) (lf 12819292335) (lf 12819292335)) (node (lf 9150562459341049888920) (lf 1044909887320236040) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056893) (lf 9395404812) (lf 1056893) (lf 1056893))) (node (node (lf 160532187676709) (lf 837761894164414504) (lf 891820483057057828) (lf 160532187676709)) (node (lf 1646665) (lf 9372080982320913285148) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 13154656324) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 882783596853755918) (lf 3195173) (lf 3195173))) (node (node (lf 3288719377) (lf 1144009973803499566) (lf 1108019656671526962) (lf 3288719377)) (node (lf 14027448463) (lf 9297996777246626889772) (lf 14027448463) (lf 14027448463)) (node (lf 201219084238894) (lf 141300532609094) (lf 201219084238894) (lf 201219084238894)) (node (lf 3342675) (lf 9076689875064563744782) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 9463472261) (lf 3162467) (lf 945838390622994452) (lf 9463472261)) (node (lf 1378133375436881971) (lf 900819991971561526) (lf 945864780647383110) (lf 1378133375436881971)) (node (lf 16174948559) (lf 9298276000423524368428) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 5239505895649074839560) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 783713206245908618) (lf 131952334995523) (lf 127553416003606) (lf 783713206245908618)) (node (lf 11585104751533025091634) (lf 1135020364117164099) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 103367511432038939215052822) (lf 9372062984415078187066) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140467) (lf 1107960283042971656) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 119307280507017) (lf 819744752848519196) (lf 15570108466) (lf 119307280507017)) (node (lf 2105533) (lf 9372026932528314974224) (lf 2105533) (lf 2105533)) (node (lf 6241820749) (lf 17248141326) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 134149814779916) (lf 3449251) (lf 3449251))) (node (node (lf 127555698294953) (lf 837764099630121004) (lf 134148204101668) (lf 127555698294953)) (node (lf 128106595147913) (lf 9298140884738121613342) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 17247387684) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 9529868302) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 2550431764) (lf 110512261177481)) (node (lf 16376070325) (lf 918836583665786938) (lf 1099005860212736104) (lf 16376070325)) (node (lf 118211795902611) (lf 9298239972726016966702) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 7231763262812585050120) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015053) (lf 918823943845543952) (lf 1044917583901671446) (lf 97316511015053)) (node (lf 8389107757) (lf 1144031964036055126) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 9372062995410194464846) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019293) (lf 8560172030501967134728) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1302559) (lf 774708756708950046) (lf 135253218738246) (lf 1302559)) (node (lf 1459212463588810818) (lf 6715425574329711493144) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9298154428528259072156) (lf 1056788) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3457297) (lf 945832893065084940) (lf 3457297) (lf 3457297))) (node (node (lf 3020201997) (lf 1116987276527599660) (lf 1044943972181000230) (lf 3020201997)) (node (lf 13893214347) (lf 9372080988917983051816) (lf 13893214347) (lf 13893214347)) (node (lf 136905372803301) (lf 141304022384678) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 1098956382188896270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143932939) (lf 3424633) (lf 134148203528212) (lf 42333143932939)) (node (lf 135252682408119) (lf 1144016568389754938) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327135158293) (lf 9372080995515052818484) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117028513516011702) (lf 74774038609928) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 46732801155093) (lf 756694357796782104) (lf 9002902903167637831702) (lf 46732801155093)) (node (lf 4228341791) (lf 1144052854756982908) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 74775447896072) (lf 5973286937) (lf 5973286937)) (node (lf 8523833439) (lf 9003056017858387312648) (lf 8523833439) (lf 8523833439))) (node (node (lf 270367) (lf 1080950779504255006) (lf 108856349081636) (lf 270367)) (node (lf 1026937276964839556) (lf 7822194192156302082076) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14967038159) (lf 1157559254720086038) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 9076743917160580661260) (lf 3391773) (lf 3391773))) (node (node (lf 516143) (lf 927837185984978990) (lf 1044943972181000242) (lf 516143)) (node (lf 14027432133) (lf 9371756731943835041836) (lf 14027432133) (lf 14027432133)) (node (lf 68726792233005) (lf 107762944933956) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490121) (lf 78072573739022) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7527046280383705464964) (lf 3539325) (lf 1044943972181000212) (lf 7527046280383705464964)) (node (lf 12416639145) (lf 981896879892283468) (lf 12416639145) (lf 12416639145)) (node (lf 1098997070630109380) (lf 7600959380553625829434) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641238745) (lf 9127215112) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 118208171548823) (lf 981874339165716504) (lf 15570108452) (lf 118208171548823)) (node (lf 17114325167) (lf 7822194185559232315408) (lf 17114325167) (lf 17114325167)) (node (lf 12765696389844770185298) (lf 141296371859464) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105597) (lf 882782497342128140) (lf 2105597) (lf 2105597))) (node (node (lf 161631833489447) (lf 927833893154439208) (lf 1098986069003108388) (lf 161631833489447)) (node (lf 40136939708425) (lf 8043555122140730982430) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105567) (lf 17248600134) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 1098956382188765198) (lf 3326245) (lf 3326245))) (node (node (lf 7583703085) (lf 837768491234181172) (lf 9002902928456405270596) (lf 7583703085)) (node (lf 14966972559) (lf 8043681230626878980140) (lf 14966972559) (lf 14966972559)) (node (lf 132506789224625) (lf 1157552661676752978) (lf 132506789224625) (lf 132506789224625)) (node (lf 3473749) (lf 9002956941965119864846) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1122313) (lf 3309923) (lf 1125982378402168852) (lf 1122313)) (node (lf 1482805) (lf 954863187500105782) (lf 9003056051943247773766) (lf 1482805)) (node (lf 14027432081) (lf 9150404811357684154414) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 630578717978099720) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354310794) (lf 734173610343907344) (lf 137449020801046) (lf 927837191354310794)) (node (lf 137451705696443) (lf 981901277938794580) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415303) (lf 9371873840927309676616) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067229403) (lf 891787497707978760) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 972878685320454294) (lf 918823944650850332) (lf 16778215474) (lf 972878685320454294)) (node (lf 1450145) (lf 6198817661073102192664) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 78068681285646) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 882782497342259212) (lf 3178761) (lf 3178761))) (node (node (lf 1044936280432255112) (lf 918828892922937388) (lf 108856349179942) (lf 1044936280432255112)) (node (lf 119310502109321) (lf 9298275992726942973982) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 17247862820) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 127552879132686) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294115631236) (lf 3457393) (lf 115454224138260) (lf 900812294115631236)) (node (lf 31339772796967) (lf 954865381221621818) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410953375891) (lf 7379517383576880857140) (lf 120410953375891) (lf 120410953375891)) (node (lf 69826975031351) (lf 9002650693891923230728) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114910844559503) (lf 963859940119330832) (lf 891795194289471510) (lf 114910844559503)) (node (lf 12685107357) (lf 1135026961187029059) (lf 12685107357) (lf 12685107357)) (node (lf 9076770979996205891734) (lf 9372081013107238862932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672121417788) (lf 7748524298456525225992) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551960982613844549654) (lf 810737553727979550) (lf 134154512400466) (lf 10551960982613844549654)) (node (lf 112713432342661) (lf 9371765728147973521432) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604059) (lf 17247387668) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 1107962482066341900) (lf 3293461) (lf 3293461))) (node (node (lf 103365905588364) (lf 1144008874291871788) (lf 1108000964973576230) (lf 103365905588364)) (node (lf 14698537099) (lf 9297942734051098345516) (lf 14698537099) (lf 14698537099)) (node (lf 136905372803241) (lf 141302814277682) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 882783596853903374) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42334217805837) (lf 3539321) (lf 115454224252948) (lf 42334217805837)) (node (lf 1515577) (lf 963880282359513160) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9371846809433940754486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393833) (lf 675614713312362504) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1243039680132513813) (lf 783709902542848024) (lf 945838392368316438) (lf 1243039680132513813)) (node (lf 8523341879) (lf 7379382255796850196496) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 74769341095944) (lf 16711885015) (lf 16711885015)) (node (lf 140204578693311) (lf 78074720927756) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1319071) (lf 1144003926154002462) (lf 135247849373732) (lf 1319071)) (node (lf 1468216364308684866) (lf 9371765730346996776988) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14966972575) (lf 1157562553255018518) (lf 14966972575) (lf 14966972575)) (node (lf 3522845) (lf 1098955282677858316) (lf 3522845) (lf 3522845))) (node (node (lf 12752126127) (lf 981880387217866798) (lf 1044950569250865202) (lf 12752126127)) (node (lf 14832738445) (lf 9371765739143089799212) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399271468) (lf 1157560357318737988) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3539277) (lf 7748515294555805351950) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1171471) (lf 3441023) (lf 1044950569250865172) (lf 1171471)) (node (lf 12416622745) (lf 1135019267223158860) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 8855355991966666555450) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360920) (lf 127552476479496) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 819742003801809042) (lf 1116982327987077144) (lf 16778215460) (lf 819742003801809042)) (node (lf 499761) (lf 9150359758868735950864) (lf 499761) (lf 499761)) (node (lf 138003542139091) (lf 76974471151628) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 1107962482066096140) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 1080956280485314600) (lf 1044943972181000228) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 6715425577628246376478) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105565) (lf 17248878696) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 675618011847245838) (lf 3260711) (lf 3260711))) (node (node (lf 11879702701) (lf 927840490224205876) (lf 945863681135755332) (lf 11879702701)) (node (lf 5436465229) (lf 8043708252224643252268) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 1157562557281550418) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3359067) (lf 9003056021156922195982) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1138821) (lf 3375457) (lf 9224470993237368012814) (lf 1138821)) (node (lf 11879686289) (lf 1080962874132160564) (lf 9003056050843736145988) (lf 11879686289)) (node (lf 7583965261) (lf 8855401020266358947884) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 141303619682412) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593105863934074890) (lf 94568939282476) (lf 134148204101652) (lf 9961593105863934074890)) (node (lf 9150418326558640242840) (lf 963883580894396494) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 47834326425623) (lf 9371873833230728282170) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 74769341120520) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 1143997876692082712) (lf 15570108454) (lf 1253401)) (node (lf 1564857) (lf 7379508356586416799760) (lf 1564857) (lf 1564857)) (node (lf 16846119123) (lf 141296639819788) (lf 16846119123) (lf 16846119123)) (node (lf 3260675) (lf 9395552268) (lf 3260675) (lf 3260675))) (node (node (lf 57727112224777) (lf 1144006675268616232) (lf 1044950569250865188) (lf 57727112224777)) (node (lf 114912455614661) (lf 8043618172535514284062) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105553) (lf 16510099574) (lf 2105553) (lf 2105553)) (node (lf 3162411) (lf 8559964868217642598414) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188989885655154697) (lf 3342697) (lf 13288128532) (lf 1188989885655154697)) (node (lf 64325255864357) (lf 1116992774085738550) (lf 1044950569519480914) (lf 64325255864357)) (node (lf 1728595) (lf 9371783754641110941742) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 630578721870413832) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 26939175854089) (lf 783705504496336912) (lf 1044917583901655062) (lf 26939175854089)) (node (lf 4094124077) (lf 1144030864524427348) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631447) (lf 9372081008709192351820) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034555501134010) (lf 882780298319118344) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10478164998020239958036) (lf 1080953531236483100) (lf 134153572876356) (lf 10478164998020239958036)) (node (lf 581699) (lf 6715371531134182948888) (lf 581699) (lf 581699)) (node (lf 14832853149) (lf 88520216379406) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 1098955282677268492) (lf 3293453) (lf 3293453))) (node (node (lf 163831125229612) (lf 954857684640227372) (lf 135247849472038) (lf 163831125229612)) (node (lf 7969930299079227113608) (lf 7822230227550390878248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 141304022384676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 78067876003854) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3309941) (lf 137447141048340) (lf 106507)) (node (lf 65424633258007) (lf 1080966176089964602) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089990970819895442) (lf 7379535397975390371892) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672215) (lf 74769206771720) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7674638256168252850316) (lf 1116982327450206224) (lf 7305793441184017317910) (lf 7674638256168252850316)) (node (lf 12684992669) (lf 1135039058432458864) (lf 12684992669) (lf 12684992669)) (node (lf 5973401673) (lf 9372063014101892137072) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975708) (lf 9224263824355973709832) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 122608365592719) (lf 918823944785068062) (lf 137454523727976) (lf 122608365592719)) (node (lf 117111747289221) (lf 6862900449926877265948) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604047) (lf 141303619682324) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 7748524300655548481548) (lf 3375385) (lf 3375385))) (node (node (lf 103365905588364) (lf 837765199141748782) (lf 1108019656671526950) (lf 103365905588364)) (node (lf 128657491869834) (lf 7600869300864496861228) (lf 128657491869834) (lf 128657491869834)) (node (lf 1080992018976014504) (lf 141303753916466) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3227975) (lf 1098956382188912654) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112710479126669) (lf 3342715) (lf 137447141163028) (lf 112710479126669)) (node (lf 3825639465) (lf 1117002666804314179) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206611) (lf 9371900852629469298742) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955257345633878072) (lf 7748308125674411048968) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447049751) (lf 837753098071392280) (lf 1107967979624955926) (lf 47832447049751)) (node (lf 12819325103) (lf 8855148803294062952464) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 891801246032773128) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708849987774) (lf 7748272099076415275020) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1315079681447624741) (lf 810740302842593320) (lf 7248166948) (lf 1315079681447624741)) (node (lf 13826064583) (lf 9298077833243826683932) (lf 13826064583) (lf 13826064583)) (node (lf 1056863) (lf 2105382) (lf 1056863) (lf 1056863)) (node (lf 3490079) (lf 78067741655054) (lf 3490079) (lf 3490079))) (node (node (lf 1450033) (lf 1116988373153112110) (lf 1099005860212703282) (lf 1450033)) (node (lf 5302181903) (lf 8043618180232095678508) (lf 5302181903) (lf 5302181903)) (node (lf 201219084517454) (lf 1044943976006484038) (lf 201219084517454) (lf 201219084517454)) (node (lf 3195219) (lf 7748524301755060109326) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 82466727706644) (lf 1335435)) (node (lf 16174686353) (lf 1144013272338382900) (lf 1126007667170312260) (lf 16174686353)) (node (lf 7583965201) (lf 9298140892434703007788) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 1157560360539963508) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198713999) (lf 102265520676922) (lf 10066739222) (lf 113811198713999)) (node (lf 4228341811) (lf 1117005968225271886) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038939215151174) (lf 9298239979323086733370) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1702429936701104218) (lf 945830694041714696) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 84628054252200188107210772) (lf 774704902311346204) (lf 13153894450) (lf 84628054252200188107210772)) (node (lf 1548473) (lf 7822320286348798918672) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 88520215658510) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 115458116829196) (lf 3326211) (lf 3326211))) (node (node (lf 128104984289417) (lf 810742501865848876) (lf 1099005860212703268) (lf 128104984289417)) (node (lf 128107132035271) (lf 7600959365160463040542) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 10804838436) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 9224047654872394416142) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110511187370117) (lf 3162479) (lf 16375513108) (lf 110511187370117)) (node (lf 12617973941) (lf 900822190994817082) (lf 1098993765584830546) (lf 12617973941)) (node (lf 1522266157712302146) (lf 9298086850338686091310) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9150688575524852891828) (lf 639585916293333000) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82209907429036952849072136) (lf 837759150552727568) (lf 82466727837718) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 1080981565829988419) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 9371927887421373104206) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372076526007534436538) (lf 1098953083654127624) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 120958896832669) (lf 1144003926019784732) (lf 127556637229126) (lf 120958896832669)) (node (lf 11953868503918762827842) (lf 7822194189957278826520) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16980353229) (lf 1157560353694859278) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 76973062012940) (lf 3375377) (lf 3375377))) (node (node (lf 1417261) (lf 981879282807103532) (lf 1098986069003108390) (lf 1417261)) (node (lf 8560262142083443753096) (lf 8855337967672552390696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098120) (lf 127550328455201) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473729) (lf 945833992576598030) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171595) (lf 3277175) (lf 115454224154644) (lf 1171595)) (node (lf 135802102669463) (lf 1135009371618508858) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995625029) (lf 9371864822732938641460) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310192311) (lf 891787497707831304) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14094090387) (lf 1143993478645571600) (lf 9076680872263355498518) (lf 14094090387)) (node (lf 1564735) (lf 1135043456478969976) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 630578723279699976) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 9076743914961557405704) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 999903581619609742) (lf 963859941058854942) (lf 137455463252086) (lf 999903581619609742)) (node (lf 954875284611965060) (lf 7379454319987958022172) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967070927) (lf 141304022384660) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 9224263826554996965388) (lf 3490073) (lf 3490073))) (node (node (lf 4228243495) (lf 918829992434565166) (lf 1098986069003108402) (lf 4228243495)) (node (lf 12249052440094493409292) (lf 8855247897879028072492) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727060930637) (lf 1157540566109143108) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408201) (lf 891790796242960398) (lf 3408201) (lf 3408201)))) (node (node (node (lf 112711552966797) (lf 3441021) (lf 1098986069003108372) (lf 112711552966797)) (node (lf 8120639529) (lf 927853684363739212) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 9298276005921082507318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 9224047651573859532808) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100615582834835) (lf 927825091357073432) (lf 13153894436) (lf 100615582834835)) (node (lf 12819292319) (lf 6641602564839673528336) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 1044923633363648520) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 76968230027276) (lf 1056889) (lf 1056889))) (node (node (lf 30239724216359) (lf 900812295390167080) (lf 945863679390810148) (lf 30239724216359)) (node (lf 44535120453701) (lf 6715371534432717832222) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 13154394180) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 891790796242714638) (lf 3227941) (lf 3227941))) (node (node (lf 7583703087) (lf 1144009971319988270) (lf 7748524331441874059332) (lf 7583703087)) (node (lf 114912858267791) (lf 9371783753541599313964) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 1157559257941311558) (lf 1974385) (lf 1974385)) (node (lf 3375445) (lf 9224263827654508593166) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 13221568645) (lf 3195235) (lf 1044917583901540372) (lf 13221568645)) (node (lf 168228903354419) (lf 918834390481076278) (lf 9002956972751445442630) (lf 168228903354419)) (node (lf 14027448465) (lf 9372080991117006307372) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 630578715964833800) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927828394321764490) (lf 139648916504643) (lf 10067214358) (lf 927828394321764490)) (node (lf 12752224443) (lf 1144027565989544014) (lf 12752224443) (lf 12752224443)) (node (lf 119311441748167) (lf 8855355999663247949896) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140459) (lf 1125974681820889096) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 119309428007063) (lf 837759151358033948) (lf 884786) (lf 119309428007063)) (node (lf 1515697) (lf 9372080975723843518480) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 78073982910478) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 135249326424076) (lf 3482023) (lf 3482023))) (node (node (lf 127555161366664) (lf 837764093187670060) (lf 137447141638180) (lf 127555161366664)) (node (lf 128107132035269) (lf 9371927861033094037534) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 141301337702436) (lf 1925283) (lf 1925283)) (node (lf 3277107) (lf 107761669537806) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261243017) (lf 3342703) (lf 3355738132) (lf 110512261243017)) (node (lf 16376103093) (lf 927843788759089210) (lf 1126035154961088620) (lf 16376103093)) (node (lf 120410819158163) (lf 9372026949020989390894) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511255) (lf 7305550239107557474312) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059469) (lf 927831143100301328) (lf 1098960780235423766) (lf 114908697059469)) (node (lf 8389107741) (lf 1080983764853276739) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 9372081009808703979598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732019261) (lf 882780301003620360) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52231030431767) (lf 774706001822973982) (lf 137452242026566) (lf 52231030431767)) (node (lf 1459212463857246274) (lf 7379508360984463310872) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1826911) (lf 2105364) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 1044912086343630860) (lf 3522833) (lf 3522833))) (node (node (lf 7315234853) (lf 1116987273641484332) (lf 108858899480614) (lf 7315234853)) (node (lf 15772377293) (lf 6641611587432091074604) (lf 15772377293) (lf 15772377293)) (node (lf 136904835899593) (lf 141300398063666) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178821) (lf 1107963581577854990) (lf 3178821) (lf 3178821)))) (node (node (node (lf 24740957921293) (lf 3449251) (lf 135247849373716) (lf 24740957921293)) (node (lf 1107989974287310998) (lf 918844286085726280) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135043605) (lf 8043618185729653817398) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661371592886) (lf 1098953083653881864) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 46732801187861) (lf 774708756306296856) (lf 9076689879462610255894) (lf 46732801187861)) (node (lf 8523341883) (lf 1144052852273938499) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 141296371138568) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 9076842994153359736840) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270365) (lf 1116982328389730334) (lf 115454224154660) (lf 270365)) (node (lf 1630279) (lf 8043555121041219354652) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1107967979624341526) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 9224317869750525509644) (lf 3440925) (lf 3440925))) (node (node (lf 385039) (lf 954858789453594670) (lf 108858899480626) (lf 385039)) (node (lf 14027432077) (lf 6863008545114027376684) (lf 14027432077) (lf 14027432077)) (node (lf 1639378441600868428) (lf 141300398391364) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3539273) (lf 1098956382189010958) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7527046286980976582794) (lf 3359103) (lf 1098987168514752532) (lf 7527046286980976582794)) (node (lf 12416639129) (lf 1080976071694614604) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364932) (lf 8855337977568157040698) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238713) (lf 107761266884616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118209782161559) (lf 981868287690825752) (lf 884772) (lf 118209782161559)) (node (lf 17114325151) (lf 7895981161854204739600) (lf 17114325151) (lf 17114325151)) (node (lf 12765696389844770185298) (lf 1157559253780561928) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105593) (lf 1044912086343385100) (lf 2105593) (lf 2105593))) (node (node (lf 161631833538599) (lf 954855490918711336) (lf 1107993268392067108) (lf 161631833538599)) (node (lf 57729259986953) (lf 6715398556030482104350) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826977) (lf 14094180434) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 1107963581577723918) (lf 3162407) (lf 3162407))) (node (node (lf 3288670225) (lf 900818892459933748) (lf 9076689904751377694788) (lf 3288670225)) (node (lf 122609439662223) (lf 8855337969871575646252) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663492304) (lf 141301337915474) (lf 140753663492304) (lf 140753663492304)) (node (lf 3359063) (lf 9076743918260092289038) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 22541666230281) (lf 3342691) (lf 294932) (lf 22541666230281)) (node (lf 33538661834789) (lf 963870386754863158) (lf 9224416980828165046342) (lf 33538661834789)) (node (lf 16174948553) (lf 9371765740242601426990) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 7231754255613330292744) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 756694357259911184) (lf 82465922514966) (lf 1187857)) (node (lf 16778756283) (lf 1080980469741125716) (lf 16778756283) (lf 16778756283)) (node (lf 119311441649815) (lf 9372026963314640552008) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067163867) (lf 945830694041731080) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7969822190145161576584) (lf 918820090991370268) (lf 108864805060676) (lf 7969822190145161576584)) (node (lf 2105521) (lf 6641539518842936737816) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 78073983025166) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 891789696731217932) (lf 3211529) (lf 3211529))) (node (node (lf 3959808045) (lf 918828887084392492) (lf 115454224252966) (lf 3959808045)) (node (lf 128106595131529) (lf 9372080983420424912926) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 141303619682340) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 9530343438) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294652502148) (lf 3482023) (lf 127550328438804) (lf 900812294652502148)) (node (lf 34638307680295) (lf 963872585778118714) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605361344659) (lf 7822239241346715402292) (lf 133605361344659) (lf 133605361344659)) (node (lf 1684415537923154006) (lf 9076437670186895654920) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 114908697043081) (lf 981874338628845584) (lf 945838390623223830) (lf 114908697043081)) (node (lf 16980091067) (lf 1144034163059310682) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061472918) (lf 9372026971011221946454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 8560181037701221892104) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10551960982613844549646) (lf 819744752982736926) (lf 135254024044626) (lf 10551960982613844549646)) (node (lf 125908377215173) (lf 7379535382582227583000) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087583) (lf 107762944606228) (lf 6376087583) (lf 6376087583)) (node (lf 3326229) (lf 7748515293456293724172) (lf 3326229) (lf 3326229))) (node (node (lf 12617908397) (lf 1144008871808360492) (lf 1126015363751493670) (lf 12617908397)) (node (lf 128657491869900) (lf 6715425585324827770924) (lf 128657491869900) (lf 128657491869900)) (node (lf 132506789159081) (lf 17247862834) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293509) (lf 891790796242862094) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9887797121270329483274) (lf 3187075) (lf 127550328553492) (lf 9887797121270329483274)) (node (lf 3825655861) (lf 981894680869027912) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 9371864823832450269238) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950943320) (lf 675614713446580232) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 810737553325326360) (lf 9002956946363166375958) (lf 1237015)) (node (lf 4228243487) (lf 6346382602065745772560) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 88519813152776) (lf 14564384921) (lf 14564384921)) (node (lf 140204310257855) (lf 639588115316588556) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319069) (lf 1144001175226966046) (lf 107756703334436) (lf 1319069)) (node (lf 1468220762355195970) (lf 7379535384781250838556) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114587295) (lf 1318948) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 1107962482066817036) (lf 3359007) (lf 3359007))) (node (node (lf 11812593806) (lf 981880382318731310) (lf 115455969345586) (lf 11812593806)) (node (lf 114912724033677) (lf 7379535393577343860780) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751503) (lf 1157562556342026308) (lf 8523751503) (lf 8523751503)) (node (lf 3440975) (lf 8560172033800502018062) (lf 3440975) (lf 3440975)))) (node (node (node (lf 25840603766799) (lf 3473791) (lf 115455969345556) (lf 25840603766799)) (node (lf 16711622837) (lf 1135019264605519939) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254355) (lf 9298077849736501100602) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302812229816) (lf 9127690248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963857191877664914) (lf 1116976278525206552) (lf 409638) (lf 963857191877664914)) (node (lf 1056825) (lf 9297933711458680799248) (lf 1056825) (lf 1056825)) (node (lf 16846135515) (lf 1157507577001721868) (lf 16846135515) (lf 16846135515)) (node (lf 3195139) (lf 1125976880844013580) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 1080956277062393896) (lf 108858899480612) (lf 22542605918217)) (node (lf 99135754491495030974873608) (lf 7896017198347805163550) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1810593) (lf 1319020) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 675618011981463566) (lf 3309863) (lf 3309863))) (node (node (lf 11879702697) (lf 954862087988478004) (lf 9002956971651933814852) (lf 11879702697)) (node (lf 5436465225) (lf 8855364991469339918380) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 141302814310504) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 9076842997451894620174) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 10066509844) (lf 1204357)) (node (lf 16174686381) (lf 1116991674574110772) (lf 9076843027138708570180) (lf 16174686381)) (node (lf 5436448785) (lf 9150548925446248644652) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 141303753916524) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961593105864873598986) (lf 95668450910254) (lf 1126034055449444372) (lf 9961593105864873598986)) (node (lf 1531963) (lf 981897974504865859) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 8855392020763685584954) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 74770146426888) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 13745439023113) (lf 734173611149213724) (lf 884774) (lf 13745439023113)) (node (lf 1564849) (lf 9371765723749927010320) (lf 1564849) (lf 1564849)) (node (lf 1126021967399051474) (lf 882782501436162060) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3285391) (lf 9395650572) (lf 3285391) (lf 3285391))) (node (node (lf 89462576903014139050622984) (lf 1144006672785104936) (lf 115455969345572) (lf 89462576903014139050622984)) (node (lf 119310502125765) (lf 8855274911780210950174) (lf 119310502125765) (lf 119310502125765)) (node (lf 1712289) (lf 17248993398) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 675618016679084046) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188989886728896521) (lf 3178861) (lf 14093533204) (lf 1188989886728896521)) (node (lf 64324987297813) (lf 1135007172595253302) (lf 9003056058540317540434) (lf 64324987297813)) (node (lf 50033618231379) (lf 7600959373956556062766) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 9076428662987640897544) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26939175837705) (lf 810737552788455440) (lf 1098960780235407382) (lf 26939175837705)) (node (lf 4094124061) (lf 1144030862041055299) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 9150548944137946316878) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501002938) (lf 891787497708077064) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10478164998020239958028) (lf 1080949679992627228) (lf 135253084520516) (lf 10478164998020239958028)) (node (lf 680003) (lf 7822176175558769311768) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 141296774512654) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 1107962482066227212) (lf 3211535) (lf 3211535))) (node (node (lf 163830319906826) (lf 963864889196724268) (lf 891820483057057830) (lf 163830319906826)) (node (lf 8560226109437932765320) (lf 7896026211044618059816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 10804936742) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 78068681310222) (lf 3375425) (lf 3375425)))) (node (node (node (lf 122891) (lf 3342709) (lf 3355754516) (lf 122891)) (node (lf 65424633159703) (lf 1080966172667043898) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089990970954113170) (lf 8855274923874838855732) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672183) (lf 74769340989448) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674638256168252850312) (lf 1134996725959720976) (lf 7748515298953851863062) (lf 7674638256168252850312)) (node (lf 16980091053) (lf 1135039055815114819) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 9372081028500401651824) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 8560235080896750436360) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 855771900802154638) (lf 927831144039825438) (lf 16375513196) (lf 855771900802154638)) (node (lf 125907840311429) (lf 8043492070646436053020) (lf 125907840311429) (lf 125907840311429)) (node (lf 6375989279) (lf 135250735710228) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 8560181039900245147660) (lf 3408153) (lf 3408153))) (node (node (lf 1433647) (lf 837765192699297838) (lf 891820483057057842) (lf 1433647)) (node (lf 1679437) (lf 7822230229749414133804) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 141304022384690) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260743) (lf 1107963581577871374) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112711552868493) (lf 3375485) (lf 945863679390810132) (lf 112711552868493)) (node (lf 3825639449) (lf 1135017068199903304) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 9371909859828724056118) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554793) (lf 8559964864919107715080) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1252047979033067543) (lf 900809545872900120) (lf 9076897045045469675542) (lf 1252047979033067543)) (node (lf 12819325087) (lf 9297870661063897497616) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 1157533965012746248) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 8559928838321111941132) (lf 2105473) (lf 2105473))) (node (node (lf 160531650773029) (lf 819747502097350696) (lf 134148203626532) (lf 160531650773029)) (node (lf 14362935495) (lf 9298113862040845713436) (lf 14362935495) (lf 14362935495)) (node (lf 778273) (lf 1318962) (lf 778273) (lf 778273)) (node (lf 3522847) (lf 78067875872782) (lf 3522847) (lf 3522847))) (node (node (lf 3288719405) (lf 1135002774548742190) (lf 1108013059601662002) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 8855274919476792344620) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 201219084517422) (lf 1157552660871446598) (lf 201219084517422) (lf 201219084517422)) (node (lf 3277139) (lf 891790798793261070) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 882787994900283412) (lf 1335443)) (node (lf 8855234388183685070992) (lf 1144013269854871604) (lf 9076897070334237114436) (lf 8855234388183685070992)) (node (lf 14027448525) (lf 9371927868729675431980) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 1157562559563251828) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938911371) (lf 113260637044803) (lf 107762206408726) (lf 96217938911371)) (node (lf 8254906427) (lf 1117005965339246659) (lf 8254906427) (lf 8254906427)) (node (lf 103366625961301253300994070) (lf 9372026955618059157562) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1702428837122097210) (lf 1044909887320260616) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 84628054252200188107210760) (lf 783715955829489692) (lf 13288128562) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 9150485859658302554128) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 10805690382) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 127552744914956) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160329) (lf 810742495423397932) (lf 1108013059601661988) (lf 128105521160329)) (node (lf 128107668906183) (lf 7896107270340352737310) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990885) (lf 8657354788) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 9529753614) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 16509747220) (lf 92919001391241)) (node (lf 134153036562613) (lf 900822184887869498) (lf 1108000964973789266) (lf 134153036562613)) (node (lf 1522266157846519874) (lf 9150548926545760272430) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9298262528114529304756) (lf 639585916427550728) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907429036952849055752) (lf 837748700024881168) (lf 891795194289373206) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 1117010366271782998) (lf 8389107765) (lf 8389107765)) (node (lf 122609976533143) (lf 9298239990318203011150) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1107960283043086344) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224588) (lf 1144000075715338268) (lf 13288439878) (lf 990895282853224588)) (node (lf 11953868503918762827842) (lf 8855211858086892765208) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14832738461) (lf 1157562552718147598) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 1107962482066243596) (lf 3408145) (lf 3408145))) (node (node (lf 3288703013) (lf 1080958479508570156) (lf 1107993268392067110) (lf 3288703013)) (node (lf 14698537165) (lf 9371846801737359360040) (lf 14698537165) (lf 14698537165)) (node (lf 1621357445551554600) (lf 127554154201126) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506497) (lf 1044913185855143950) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 3375481) (lf 127550328455188) (lf 1155085)) (node (lf 135802505322647) (lf 1135009369000796218) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135158341) (lf 9298113875234985246772) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 945830694041583624) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 29139004497941) (lf 734172511369134104) (lf 7748524306153106620438) (lf 29139004497941)) (node (lf 4228341815) (lf 1144050655733727352) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 1157502079175065608) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 9224317867551502254088) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 981874339568369694) (lf 3355754532) (lf 8191210140627843072142)) (node (lf 1026932878649892996) (lf 6641602571436743295004) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17114587355) (lf 10805755926) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 8560235083095773691916) (lf 3522841) (lf 3522841))) (node (node (lf 3154436111) (lf 918829986596020270) (lf 1107993268392067122) (lf 3154436111)) (node (lf 12249124504285802504204) (lf 9150395803058917769260) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930605) (lf 1044942876494856260) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 945833992576712718) (lf 3424585) (lf 3424585)))) (node (node (node (lf 6346382602072256233604) (lf 3473789) (lf 1107993268392067092) (lf 6346382602072256233604)) (node (lf 8120639513) (lf 954875282128011340) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573217476) (lf 9372062982216054931510) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456441) (lf 9127100424) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118207768879251) (lf 954852741401444376) (lf 13288128548) (lf 118207768879251)) (node (lf 17114325175) (lf 6862963493724590800912) (lf 17114325175) (lf 17114325175)) (node (lf 67626206978131) (lf 1157552656710696968) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056881) (lf 76968364245004) (lf 1056881) (lf 1056881))) (node (node (lf 1324087980348211239) (lf 900812289283219496) (lf 1044942872669356068) (lf 1324087980348211239)) (node (lf 48933166964805) (lf 7895963155152276619294) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827033) (lf 13288874054) (lf 1827033) (lf 1827033)) (node (lf 3260709) (lf 945833992576466958) (lf 3260709) (lf 3260709))) (node (node (lf 3288703017) (lf 819754099167117364) (lf 8560181070686570725444) (lf 3288703017)) (node (lf 14966972615) (lf 7527172396562072010796) (lf 14966972615) (lf 14966972615)) (node (lf 7584194665) (lf 1157562556476244038) (lf 7584194665) (lf 7584194665)) (node (lf 3391829) (lf 8560235084195285319694) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13221601413) (lf 3228003) (lf 1098960780235292692) (lf 13221601413)) (node (lf 168229171789875) (lf 927841589735833654) (lf 9224317901636362715206) (lf 168229171789875)) (node (lf 14027432137) (lf 7600878309163263246382) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 630578717038575624) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927837190414786698) (lf 734170311808974864) (lf 134150485868566) (lf 927837190414786698)) (node (lf 137451705696443) (lf 1144027563506122819) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415315) (lf 9298077857433082495048) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140443) (lf 74770146443272) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 828750302635278472) (lf 837755297094647836) (lf 16375513138) (lf 828750302635278472)) (node (lf 1515681) (lf 6346382606463792283672) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 88520215805966) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 137448349712396) (lf 3514795) (lf 3514795))) (node (node (lf 127555698237576) (lf 900814494413422636) (lf 1126035154961088548) (lf 127555698237576)) (node (lf 114912455598217) (lf 9298239963929923944478) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 127554154201124) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 108861181181966) (lf 3309875) (lf 3309875)))) (node (node (node (lf 756688309946753156) (lf 3408241) (lf 107756703219732) (lf 756688309946753156)) (node (lf 134153036562613) (lf 927843783054745658) (lf 134153036562613) (lf 134153036562613)) (node (lf 133604958691475) (lf 9372062977818008420398) (lf 133604958691475) (lf 133604958691475)) (node (lf 69827109511223) (lf 8559928836122088685576) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316511015049) (lf 954852740864573456) (lf 1107967979624382486) (lf 97316511015049)) (node (lf 12685107381) (lf 1117012565295038554) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 9298239993616737894484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 9002893888271801679880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10551816850933027094542) (lf 783715955963707422) (lf 127557442535506) (lf 10551816850933027094542)) (node (lf 117111747322053) (lf 7896017195049270280216) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 17247272980) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 76973062111244) (lf 3178773) (lf 3178773))) (node (node (lf 7315234829) (lf 1135001675037114412) (lf 1107994367903711270) (lf 7315234829)) (node (lf 14698520715) (lf 7379481350381815316524) (lf 14698520715) (lf 14698520715)) (node (lf 128108474212521) (lf 108862456250418) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195205) (lf 1125977980355772430) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42333143965709) (lf 3473785) (lf 107756703334420) (lf 42333143965709)) (node (lf 135252279746710) (lf 927851485340483656) (lf 135252279746710) (lf 135252279746710)) (node (lf 102762974726248130400632900) (lf 9297996782744185028662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050111280234678) (lf 1107960283042840584) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1243039678521868309) (lf 774702703288090648) (lf 9224263832052555104278) (lf 1243039678521868309)) (node (lf 4228309039) (lf 6346364587667236257808) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 10805641224) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 1098953083654602760) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270361) (lf 1134996726899245086) (lf 127550328455204) (lf 270361)) (node (lf 47834058006599) (lf 9297933718055750565916) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 1107967980363235350) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 1044912086612508684) (lf 3473693) (lf 3473693))) (node (node (lf 3154436111) (lf 954858784151855150) (lf 1098987168514752562) (lf 3154436111)) (node (lf 14832738501) (lf 8043600165833586163756) (lf 14832738501) (lf 14832738501)) (node (lf 1639378441600868396) (lf 1098986072023400516) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3391821) (lf 1125977980355887118) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7527046286980775231620) (lf 3383707) (lf 1107994367903711252) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 1080976068271767619) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716100) (lf 9298059835337991585850) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905641107641) (lf 108860778528776) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118208171532435) (lf 1080953530968047640) (lf 16375513124) (lf 118208171532435)) (node (lf 9371806279240076607646) (lf 8043555114444149587984) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1558312547588472923) (lf 1107974028146950152) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 2105585) (lf 76973061865484) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 963862690173468712) (lf 1126007667169984548) (lf 1384489)) (node (lf 57729259970569) (lf 7379481342685233922078) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 17248698450) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 1125977980355641358) (lf 3211559) (lf 3211559))) (node (node (lf 7583703081) (lf 918833290969448500) (lf 9224263857341322543172) (lf 7583703081)) (node (lf 999913480378695822) (lf 9150485875051465343020) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140753663492272) (lf 1157559258746617938) (lf 140753663492272) (lf 140753663492272)) (node (lf 3424599) (lf 9224317870850037137422) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 40133852274697) (lf 3178857) (lf 311316) (lf 40133852274697)) (node (lf 29140480991253) (lf 981884785264377910) (lf 1098987168515063878) (lf 29140480991253)) (node (lf 14027399313) (lf 7600896323561772761134) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 7305541231908302716936) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 82466727821334) (lf 9346855575561)) (node (lf 16778772667) (lf 1080980466318344259) (lf 16778772667) (lf 16778772667)) (node (lf 135804250415255) (lf 9372081006510169096264) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067032763) (lf 1044909887320277000) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972878685320454280) (lf 927831143905607708) (lf 115461874925636) (lf 972878685320454280)) (node (lf 2105505) (lf 9297870665461944008728) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 891801246435426318) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 945832893064970252) (lf 3293449) (lf 3293449))) (node (node (lf 3154485259) (lf 927836092177694764) (lf 127550328553510) (lf 3154485259)) (node (lf 128107132035209) (lf 6641602578033813061672) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 135247849357345) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 134149948997646) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294652559497) (lf 3506545) (lf 7248052244) (lf 900812294652559497)) (node (lf 34638307680279) (lf 963872580610580538) (lf 34638307680279) (lf 34638307680279)) (node (lf 1089990970954121427) (lf 7896026217641687826484) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684412239320891446) (lf 9224011622776840503304) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 114910844559497) (lf 981863889644314640) (lf 1044917583901769750) (lf 114910844559497)) (node (lf 12685058221) (lf 1144034160575987779) (lf 12685058221) (lf 12685058221)) (node (lf 9076798001593970114710) (lf 9372081014206750490710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245789) (lf 891787500258377736) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550765582) (lf 837759151492251678) (lf 137453047332946) (lf 86441664369572614550765582)) (node (lf 117111478853765) (lf 8855274908481676066840) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054863) (lf 141301337702420) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 8560172032700990390284) (lf 3211543) (lf 3211543))) (node (node (lf 11812577420) (lf 810743601377476654) (lf 1099005860212703270) (lf 11812577420)) (node (lf 119860593524874) (lf 6862999537914772619308) (lf 119860593524874) (lf 119860593524874)) (node (lf 136904835670185) (lf 141303619682354) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342661) (lf 945833992576614414) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552835723) (lf 3219847) (lf 7248166932) (lf 112711552835723)) (node (lf 3825655849) (lf 1080973872671359048) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 7896134305132256542774) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950943288) (lf 675614714251886600) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 30238650343447) (lf 810731500307120152) (lf 9076743922658138800150) (lf 30238650343447)) (node (lf 8523341871) (lf 7379400270195359711248) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 88519813251080) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619870) (lf 639588115450806284) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319065) (lf 774711505823563816) (lf 108856349179940) (lf 1319065)) (node (lf 1468220762757849154) (lf 9297996768450533867548) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 778333) (lf 1056804) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 9224479999337111142412) (lf 3408159) (lf 3408159))) (node (node (lf 104465417232526) (lf 1080959579020197934) (lf 1098993765584617522) (lf 104465417232526)) (node (lf 121509793800333) (lf 7527109346167288709164) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751471) (lf 945864778902454305) (lf 8523751471) (lf 8523751471)) (node (lf 3457359) (lf 882783599538503694) (lf 3457359) (lf 3457359)))) (node (node (node (lf 43432789811215) (lf 3506559) (lf 1098993765584617492) (lf 43432789811215)) (node (lf 12416524441) (lf 1144026466477916236) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254295) (lf 8043708259921224646714) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445854497302006923448) (lf 134149546344456) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 963870386017198226) (lf 1134996726496591896) (lf 13153894438) (lf 963870386017198226)) (node (lf 1056817) (lf 9371720687753653223440) (lf 1056817) (lf 1056817)) (node (lf 14967070931) (lf 10805673996) (lf 14967070931) (lf 14967070931)) (node (lf 3219847) (lf 675616913275142156) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 1116985077504344104) (lf 1098987168514752548) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 7379517371482252951582) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1777873) (lf 2105452) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 7231799294908138962958) (lf 3326247) (lf 3326247))) (node (node (lf 11879702673) (lf 963869287243235380) (lf 9076743947946906239044) (lf 11879702673)) (node (lf 7583965263) (lf 9371873825534146887724) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 1157559260223012968) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 1098956382189486094) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p41927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc437b8c6b0de631c42c2857b18c6173c2e68bdb18ba4d549a7934907c2013c033806d160e2d6c0ac81f90a3a0ad49a2872f26af1c443a98126a6ab1bc437a8c6f0b020c7c18c826f26a24cea9a7c6f10dea31bc63284cd0de631c430586f718d6318c2e68c5d0b9e2f6c373831d0626199442987130e624d5499c8b0703f24d3a9aac6f10dea31bc63284cd0de631c430586e70cca214c38987310dee31ac63185cd18ba173c5ed831d06264d2c9a7c1c5268b013c0338b0702b24d12631c6f10dea31bc37b8c6b0de631c43738cf31bfa0e4c1ce934b18c620e4389885326a24d3c632860b099a19929a7c6f10dea31bc67993511bfa0e4c1ce8dd51bd60dac5158449269e131c1ae833326a7497c3e0535184da09bc5d4803516754d3e6798dfd07260e7437886f718d64d2c63188390e26214c37a8c6f0dce16042bd8665269b182423b4c638de21bdc63586e70b0a15ec2b985f1080a0ffc2068c5d18c62c1c1f080b107ed4d2e0fb81f9175200cc58353498de21bdc63586f318e20cdc62e85cd19e60e746fe534783f24d1620680aea6870abc35e52e7a5ce2d6a9a0c851267f21ac434533da6722c1c00e933b823e2cea99cc585063e0c7403380c8865b0cb43df877302d54cde3b887bd90061ef2621c23718854cd638c874ea66736ec1488e02a663383c1488dbea65f0cc4996c58b0f6a4cae42e8812a653342c0d98d9aa64f15ec18f831302614c9614892928fcf10bc382c0030fce20cc38253238b0a160400b801307594c8601387750e37217438d52878eee05d23bfc77f250e0d7298fc4a906d14c76113816aa6371bc42ac8588a6330b9c0a653178b761a025afc5110a6e4c3a5a8cb5105520a945ab4b5196a20acc5af53158dda131c29b856aa6270c043319311a5d61eaa97ec41725f94c3e9698128a61b15cc1fb530b861615cc0a653098ad61b5443a8804a60f0574096530582ba0aec1718320a6070c54980c30503b14bfe0fd81c0a5fb0cdc1d252fb89be11c297cc4110a9a4bcc2c483af09be0d4a2fdc6f7083a17ea97bc60304a94bd637b85faa5e7147c2908352a5e31ea4180523f8b1648fc0d34b8d8bde17a25bbcb8d010201fc5bb4b8d971a01f4613505584824152977c6030c9d4bb626392d2a51b1c64408473fa51a1cfa975c71310a54b4e2b5875310d6201a091d2d302454ba60ae852f25cf01b4097480d90d61fba38bc717101a15aa43ac87710e94b9642f873e8f3721ac3cd52e389ca19fa970c59d06a14b7e2df86809a03340c6808320a5bb080c15f81ba9b47368c6d28320a5b716fc31352d9825208ac3aa879d90aa1e7296bc6030b31045e0af8116828f056c0a352d5882e0cdc1d652d38eb20c0438b87ae9637056c0af8b1aa5a30b8c14a411d82be0472967c77910961ca2966c86b0ea54b2e180883b107a1eb2964c84b10c14b1e2b587fb10ee20123fac8770fe94b163c2882790ba209a961c7850df6209c2ed52c18eee05c240ac8150b1532be25386528e8320cc3a04c2b8dee1bcc3788cb50bbe32ba5dcc6f3177230aa95fc5850af6004400a801307c14af618e83132577005c0e252b9a55a0d6a3e4c8030f914ade02381cf03554ad693c8774a5130124944470f8e1e1e3a959c7090f194ac6387877ea55f1dfc1af92878e1e1f2a393c85f0e4d1bfe37f8174a4ff090c943927ea55b1f24401877ca5431c1400152978f86217c3f247078de61bc4189830b0b961c1c14a86a8a4b30cd43c4c7b50df61be637c80028e071e240b387030ed92066193844f253d1dce38787728f2b49040d247078f2a141427685cb063a0c2c6dc81db252e0c9c37a86f106320c2c3018dc504a6162c0e8881925421c1c3f39259085d4aae00b83d906a54aa60de8076885b0c9c21652a7a4be1f8a92bc00324ae05aa39bc85d0e6d4a96193860d0c16085c948842ca547200c3f4529b864e184494f529990661f9a3cac505253217fc3018d771b064a6c185831904a61e52636c1d1034d1e5627687950e0e2064193858a8f2b0c9c37a86f30f2a1f9c10a8c6d08594a8619386f50de207442c58c1d1836206431a87070fce10ba3bbc58b0eee217c40a529b8486383419384ed25364a7e216929d8fce1c1c93e529b88a6352a94cc5cb252f1bcc378831306164a5614a86a4a5270c9c217821925231fa44018796a51f075c0ba528d90be1e4a945c24324d7162c9358218a513005c0084c6d8c1e184463646ff8eee1bfc3c982188427084c943c175250b48dc3c952838f264a0637f877702e549fe1218218a4fb20642c5527b8f2249e642e8768a4ef49c4935858aa4eb1bd4939c6f306320c4c1168628a4e3088410b472390ba1c8a937c22324db162c10b926b903249a641987948e03212c3805267835a499692081a8a4c7012404b52598c7230de31d8c36996718e46594bb98dee1bcc92c8bb8a4c31c04001525f90ba1ed292ec6f50de2129c327525b809202c404b52598dee1bcc2e885d31865494e0ba8bbba4a61dda5dccbbb0b9a2ee2385c58b10361c2638587090005495e3b4885d0df149560248010a4a71bfc37ec6fd000549462c5835f249f2054926c85f0f85492e2c5923f035549264258788a48f1c0c922c8170b15490e2548446a483162c91fc789247b212c40b523b82ea48e63c3923790be1dda214c3270851) (ReplayFast.packedGroup 6 0x440779367162632c49b480ae99634d4462ec407196231729b4d3510dee1bc418e831303e206ec6085367805e00c45d740ef863e0c6437886f70dea33143a3935b1682160408d82690de6331c30686e710a219843d4875f056a05549a88585063a04e465e80f301ea2e6409a82d9026e0c0403d80a101dd04e6403875f0de61bc437b8cc70a3a05549a886f5198a1b9c2c2831f063a18e409a80f11732150c2b5813900f6028c077c0c5162503b637886f50dee331407780ed197a18e409a402b805a00ac5d7535b84d2055426a80cf02194d4637b86f126a22d046718c510af60c7c189935b019e34d299cc15726714d9637a86f308ce180431353638602043c3d5874990aa1d229b0c22d18854d7e237862aa6bb1eac180535b825a2da29acc59d0b814c469888300a6af055c08880af26ab1d2442a8730a6a34b4c9a886f70de21bd466280ef01da32f409a86550c72361a9a8d34f0dee1bc45648c648f3f21dc3cf534f8b020c7c18c8013023d4b4e18f83190b02046a689d2d3024d32c637b86f10b0a0c7c18e804d076603149858cb116262e6403f8d12a69b09bc3308111269721649a4c80f0e994d0e026801099df16a4677533d856a04a26f3c60d2685339e13486648fdf339c3f78dcb06ea37425d7c6f70de22ebc2d28de6975f1bdc3788baf19394cee3ae88048e2b1c54399475d90ee1d7299cc1110ea604a2993c6410f26212642f8848a5cf1bd437986f10bfa193c328862908f208e410d842b25b34a4410a4d519aa236f418c830b04aa381c12281349a870bec6264ce78fde0ddc6734c4d8dee1bcc3788c4d1a86331a6f3c5ab1761328e5d985a519452ebe2d38bae99df00846774d9b8dea1bcc3788cc90c7232fa6a1c5d11829313637b86f11899339e1b98de69947008c6774c4d8b9a174c6084bf98de21bdc65186f3194a31342e78bf8989b36f46cd86f119c6313410f8d4299c70c64189822c98df0e741a74c6b866a319e99b816898cb012c0084c638e321cd25fcc2fb17f1317618e86f10de6329437b8ca3062607145fc85cf2651316e927858a98871bd437985810af618a4315860108dd2ea60aa92d897070c7c2bd831302592d6e2c2831f063a00cc0644b3ba65a0cd2409c8130b151d4e3a9886b0e8d20ee38a883a960f0c641898609046d20de37b86f50b8600d42e047ef99ce338c1b88cee8fa319941c187b590ae18c641e87d08c5718c42c7862a8f07004c0084713802a066a37dc7190f0504d609a8d83026a1bc437a8c6f0de631c418c8313160d04d637886f718d61bd4637813518b6169420486f318e21b9c2bd831f0626182417d8bdb03e6173c15985f1106e1c4443486bd0a3a2e0a17dc31d062606f209ac6f10dea31bc37b8c6b0de631c42c28581026a006c37d8c5d0b9a0bec632860b1c0a1c4c1d68dd50b36189c3008df508a2350a389c6f50de60c64189859f045a18c217dc585026a006c2c087ef0756168c3da83290de21bdc63586fb18ba10143798c710b9a146437a8c6f0dce0c641898713009e0f443eb87d90e221c5441b886f0be20bec35e8609160f183462147ef8f6a1bc437b8c6b0de631c437d8c5d0b9a04d400d86f518de0c7418c83891bfa169c0cc8ba88e271bc437d8c5d026a006c2c2831f063a03243898b068f6b04d400d85810b0a0e9437886f718d61bcc63886fb18ba17342bd831f0632350c08f846f1676041c6a880cb095203fa37dc13500361bdc37a85850b0215ec3da86fb066e0eb42e1859b08ed1bee37886f718d61ed45d4813500361bcc6388581063e0c6437d85cf267a2f6a37dc6f30de231c437a8c6f18ca182c37b8c6b0f6a2ea42d383c71bfa38142cd86fa8f6b04d400d86f10b0a16042bd831f06320c4c3f787b50b460eb419b8c651a86047c59d80d117051ed63f78b5b1c0a0f1c6fe85b718c61bee1b586f114561bd437985810ae618c4313821b0bfa18047038df51b7a08543c886fb0f6a0cc46ea83891bd612d42418c6698c71fbc6fe85b716b6381409a801b0de228a42c0857b063e0c6419b92fd1a86047c2378b3b0c02041c2cc8d5107624c7a5adc6f10dea31bc3798c710b0215ec304860b18ca0cdc23b47ef826a006c37886f718d61bcc63885850b0215ec2e7935517b64ce458387ef07c20eb4027806d0b462d6c9738c65264e4d346315327826a006c37886f518de160418f831909aa4cea631c6f30de231c415a851d02b21bd463786e718c54b9e37986f118e20ad428e81590dea31bc373860b099a318e332935710a11fbe37886f718d61bcc63885cf17b64d5409a801b0dea31bc37385810af60c7c18c831306520cdc632860b099a145463185a30cca214438887ef08ba047c59d80d125cd318e09a801b063a0c640cd41358de21bd463786f718d60c7418c8c630b46169c5d4813503350f3e38887d7079d1c4e37886f718d61bcc63885cd1a16015c99341358de21bdc63586f518de318c2d38ba900662c1c01a8b3b26a24d2c09a8713268a2f6c02a9327a64e2d6a9a2c31d06260712389c6f30de231c437b8c6b063a0c4c68585cf03762f6a09ac6f10dee31ac20686f518de13540ab857b063e0c4c02780af0e621ccc38987150e921eb4405810f026a2e0e0968b5a826b037437986f118e21b9c2b9831f0616147415a856b060204d40a58b8298c7)) (q (ReplayFast.packedGroup 6 0x4b431286f30de2305441b8b42982b013c096801b014a168c30486f30de21bd4664802b0dce055c13784d50cca214c42a8731182a4d1c58a4c158dea04b40528c390c4a1bdc01985c2975f1bd45d747d7815e1d3602a81c5182904b6312831906264d8437986f10dea332418f83190b02047c5a184d504de182405285a30dce199442c880f0e9a055c62180dd021e30e4428886b0fae16142bd831d06260ca46518337194a04b409880c916d62c549ad801d00ae314c5d992dd026d04b601584050de61bc418f857b0626013c0968b6b0a360f32651c6f30de21b9c30480a50b460c7c18c8581023e2d0c37a8cc9188603745ac857b0626323c65d4c439872029465183890c4a338c6214ca398721bcc378831f0632160408f8b430b0a0e945b48ca299731bd4378864e994716042b984b70dea1bc457f85fd0c9d2bfe37986f106320c2c57f4c398dea02943128baf8dee1702052c31f0af60c4c09686f10de602946718c529733178461c4b078de21bcc37a8cc90056327c2d28d7a814b1bcc3788b6b0c4a182437a8cc900561b9c18f85810632086c1348c43065202945a1811f00361f445838c9e8fa310242d284d10fa12c1e3128c43063e0c642c0811f002a1bcc37a862b0de22dac19b8031194a2c5402b82fb00f204da052c6250dea1bcc10d86290bfa310c5b4862b055a1bc4664826902aa00ac26a80cf1a82169464f8337194a146c58380dd014a0432312c6f30de2189417d8c1495ff095457f46258de21bcc65c862518a6166c2cf831f0af60c4c5d7812d17312ebe37986f10dea33242c28581063a0c640cd83ad17662ebc65e4b999732166c65181ad009601bc37986f116d632e43128c530dea33240158cc1193e16946cc8d4102c6033c5d9802f168533062cd86f30de21bd4664802b006632e45d986250b4e314c65ec1631b312e662cf86f30de20c7c2bd8313268a2e640988c15194a04dc02d8b6a99471bcc37886f5199200ac18e831926464d3c0098c9f1686066c6514cb986260c6437986f5045a18aa658cd99036a37f2647c0d1025a2daa638c60124e92bfe57f8c7098bb17f4628c59b0b312d0628e933d16821af2626c5970021304625480fc826f04dc5fc4bb1802a0e2c1a74b998b0a15ec1f04b698b3e4d9257fc6f30de2366c57f8cbe96b3055c13784d5021a4d2c3324b4190e21d66407875896270e2c01e4b0780561bcc37885810ae60c7c18c830b0972354408d82550b9a04d46cd8cbf16862bfe0718d5895c30d141f048698b3e1662196c32306591d9e19b83e08e331c643b347a99b160a446b447538b4e09b4388d2cb0be115862b08ae100b62bfa2b0c05700b22d6217ccdb11c02090c6dd402b8dee1bc42bd831f06264d44015813116d104e61c58038826f313468540ed82aa03b2077c4cd02aa09bc06880ed822202963a98124805700ac06e86f70de61bc42b9831f06320c2c0a58b99014a33040778b4101be04d40768d8b0b964bdc35140ed8de61bc437b8cc706260c2c34186890532323a052c02b01ba1bc437b8581063e0c6407686f10dee029465c80d11a6903be01580dd25a503b608d8b40814b1bc437b830b0ae600ac06e831f02962e643798cc70dea331437385810af6135413780e1197a10c425c85070c661a0c047860d19c63142047c2b50a3a1ae49a0866080574d4437b86f1063a0c64189830b038a3044015808f036a3402047c02b0de21bdc9a88313063a0714047402b8de21bdc015871110d21bcc66382b50a3a1bd466286e71bce1af45838c50811f06dc608402b8de21bdc0aa93510dea33142c2831f063a1d1c42880a518a200ac5a084d504de043c00d80c9162600745d886e7063a0c641898237033618242d186648057160418f8319023621449a886f10dea1bdc66286e70b0a0c7c18e8137197a131c0158b1301924d9c0178031176217241368d090272198a015c6f10dea1bdc6628137197a029462880ef005609b417c8bb080571bc437b80a518a204dc65e87a902aa1bcc37886f7198e0ad437388510dea331426380ef0602201c2c0831f06320c4c08f808f005608dc3048664811f0c6437886f50dee33142638ac90dce0c4c047801101da08c43048660811f1bc437a86f7198a131c3798cc70a3a05549a886e7011e2e642a18c5d0ad5023e37b86f10ae60c7c0788135059e0b5c6478c35011e4c6217cc31f0632160408f801b0de21bd437b8cc5098e201c39786f3198e14740aa86e7006a3274205856b015a150c03d930b173104de37886f70f521bcc66382b502aa1bd466286e701e603d45cc813504c60b6418086f10dee0294628875f02aa4d442c2831f063a03bc58980c500f604da077d3510dee1bc40fa81f117624b7460840a58f521d7c3a386f30de21bdc66382b502aa4d4437a8cc50dce161418f831d04d24d6c5a080ef0ac2131c2688cbd193a4b4c07980f5173204d416c8301027e01ec0628b13014a1bdc378858106320be40fa80a1176204fc01a8b9901e60472052c6f10dee1bd466280ef09a232742638cbd0ac21d1c9ad8b4104d21ea43af86f3198e0ad40aa93510dce33f407980f5173204d416c8301027e07d40528bb1006a333a077c6f10dee1bd4662874726b62d0413486f3198e1834428872f02aa2b243738581063e0c643308665023e046c00d802b01da) (q (ReplayFast.packedGroup 6 0x7760ee830703c504d609a8c271831333e1928624999349343b547e98dea1bc432882390fd1317e1d18015075504d609a86f50de2317a3f4c58b103649ac4018c950fd1320e36888608c9703ec32580fc98ff31fc64a8c82998f1ac46ff4c838de61bc46414cb38da200aa640c2231a99059611081648e57200c3954c6189160d7a60fcc81183d04d637a86f118c232cc09a4c618c6a18ec6304cc58cb618fa654c6b10c25321637986f119092136419884c90c720cc4314c5f98be32a265fcdef197e3842661d241256d3306192835f249a1e1a65fc4831bf51f0e42f87c306b70c941ad4cbb864a0c8c6e54c6982d61da62c5932b0ed1315662a8c950de604d462a868718d1205e358858b0d1e4b2440b4c97864a325a65cc325257205d2656c84b1061329e42e876902cd2b862c2857b15c117261b581770b912186348924710c1317e62f8637194d32ae2378626990b14143514c81984e1bdc3788c810bbe3212612c23924d51e3e3c786910f4a2192610c47924a1307e37b86f1183e30942ee8c20994b4a7421747e98fd210ba64dc033012932663bb8172986330843438c3298371b442f54c198dea1bc460d8c310c6e18d460c4c318de21bd460d81350c7230c2417c85f105d325e957817498af38346fc8b691bb5207640e858a98ab1bcc09a8c550d0a315a64ac68b0d120292641cc7f195a1a1c6554c7f8de61bc463f8c850d0a320a606c68517d52f965f286871819309e2f185e100552fbe2c5924f06b52c2e6138c9b0bbe3262394cc9717de173c64a470196ee2c2a043c08700061c043944c9f82aa034413581108fab04441c0874f8faa1d3a30cc6190c421662647c6ef03ee16a42f84c37840a0312617c54f0dc9306e60d8c37185d0ea6210820d018d0e9e1d3857f075131be16486ca98a7105c2908588982b057c079814e9767107c062413182ba04c25d7c2b50d752e663ae8744970700542ce8c6e96d703d413a812e968713642a984110b112c562b5933b027d2c1e344821122352bfe265832b06f520de0aa82a702491f5e26480e102191dfe0ac80570a3604a23a6c15505620154094473580da0b1497f473386220c3c20d806501910c7e37585150c221af211bc221044e416209bc04b077d04be26e811a814b1bcc3788b8316d604bc05286f30de216042bd8319062611dc65d8c1501aa1d32097c137046e01340974237814a1bcc37886f519920c7c2c285810af60c7418c8313002a005c09880c9046e047c5b58b1518a62d0c0678d4519aa183c00f8cbb067e327a097c6f30de22b4c09780108c4b1dfc0b9412f8e6a04bc05286f30de21bd4664831f0b020c6418986251a8a0e7408f8b430e6632ec307874d8462314a39ac12f0de61bc418f8581063218941ce811f16861ccc65d80d117062daa399c0a50b0215ec23884370866032c65c8afe8c4b04bc2ce8bae825f04dc03d86f30de21bd4664802b063e16142c0857b062618940978cbb099a20dc2d285a7193e2ecc1d58033006a006c3eb8b151686056420680ad04de1ccc41e874b191e0442097c837025e189409b807b014a1bcc37886f519922b4c01585850b0215ec2d285a7193e2ecc1d58337067e00cc00d87d7194a004458a840502b202b439a87b3102211c42198435197e330c2869314825f189409b807b0de61bc437a8cc900560c7c2c285810af60c4c024812f16d605546bd85a50b4e327c5d983ab0066006c3eb8035162a2d0c206826f09aa02b4399883d0e962e640884625960e0e2c37986f10dea3324015831d0632066c5d985a7106d04de37986f10dea3324015831d063204dc312874d197a348c2d285a7193e2ecc1c5819a997b1bdc37a8cb587124d623a6c0a50c4a1d346954625826e189465e83930712029437986f1063e16042bd8319062608dc08f874d08ee314c5a18cb51a8932f63128137014a1bcc37886f5199200ac2c0857b063a0c641898237106e314c2d38bb303360e2c01a8c1508ee2d0c65ac0d31975189637986f10dea33240158c9f0b4a189465a8837814a37fc6cc86f30de20c641898836996b00ac37986f1193e102437a8cc909a204dc1aa85a507021f4c4078859014a1bdc3738319062617042ce82370e9a339c62946258de61bc464f831f0b0a0c7400d80c7162a027c3124c438c0a4972312c6f10de60c7c18c8581023e2d0c05286f5199200ac00f8c4319ea189466a4ca387b2012c0384c4389aa10340fc81590b4a007c057838318731cd43eac7b30fa9305605286f30de20c641898d45046e34dc62982211a752e6605286f30de20c7c2bd8319062604c411b8b6b019e314a5adc5810af611da429c0d10a2e4ce241bcd41046e089c62947d780561bcc37881f703f22ecc0198b148c4b029437986f10b0215ec19484550c4904de2c28573063a0c2c09b474d814a1bcc37886f5199216042bd8319062608dc23b8c530c1e32ea312c477197504de1fb81e10de61bc465a8b99005504b60fc840d0155029605285a30c4a182437986f10dea332437b86e7063e15ec189812d187220dc0988b6b026e2d0c13784d50cca214c42a87310e9a2d6c2e1474d82aa006c01586f30de20c741898b1503f210343eb41378de61bc4189857b063e20dc0988b6b014a04b461c839d063a00c458a874d0b0a15ec18e8313038a0f8409b4837814a) (ReplayFast.packedGroup 6 0x502e4bd89850bbe258aa04c9eb0bba277aa03c1d102e11c0e38181a898631bdc3798c30a80b4cfc3d748538c4e1124429528783a24a1aa01c1d102e930ce2ee8c329b6736cc70882431b8d50066fc86d11bf5352e6a686d11a954a06940876a8e43009c1ad87210f954ffe0228708a7fb074491f53fb9bde37741b88e0297fb309c37b86f117fa177c5ff53f9808a069a9fbc37126fd4fd69a9835aa6ff0d6c9bf87c0a7e70dc499753f184ee19fa9f7c005018a030c104803ca7db08042fc53eb85e205329f4c03504fe047a9f3c5ef271a17629f2c36b0b894f8e17593e184ea094a9efc09b012a4f760ff80c8a7b7074496053d9a67e4bc29ebc24302e54f561738294a7a7112421f53d1852a1ab29e7c30f062a08c29e6c2b705294f2e1228218a793052c04d4d779aee35d419053c78bfe188c35553c5848608529e1c41925e94f0625a80fca77f113c82953bd89c6046a9ddc4192773081c2fc53b7909a1dea963d2c709e94ed61b98e7aa76742fc1b890b8a763120c1ae53af89da10b261bc41b186d4eb6215836b08f20d9a9a8c70f106901e61ce935080eb01e40028074a7571aac35282ef185d4ea635686a3057a1b329d3c01300794e9616186cca74709dc33e539fa73e01c282cc76d249206a212cc445087e001c23c905884af09641828256a7430dc4198539f858a06f29cec46706a14e6e0c08172a733167c2338352a72f090c72f53958c62201a9c9d38508894e4627d85010b114e3e35586cd06061b929c6c82710254e2e2cf834ea713119c9c3c443270b001c1a953838c0e111a9c0c0b300dd4dfe92f8330a6fb06dc78c47898f120cc29bdc4190bf14de620985f8a6ef086c31553758bde16ba9b9c1fb03794dc6229842a98a317fc628536f848a4c2a9b6c6590b850cbe1b5832ea6d707fc0ed5369802a0e2c1a8536784de1ec29b2c38506c91aa61c483648d4f1aa42c986a6a6c305f40b3535b83aa069a9acc1d5247d4d4600a92e0a69b0f1c2ec534786e6396a9a2c24702e94cf63b28300a6774bac43d532b8fbe201a991c38906cd4c66140931789b619f298ac4ed085d4c3e2ce8598a617088410a52fd837a26ea97bc25325d309d407e52e7861a06f2971c17d25814b7e31f85ab02e54b760e781a6a5b306d40b552d386e20d72965c0b100754ae61bb8e76a55f196c30a4b5f96be162a946d297085549ee3848797042949d610a80d3085549761118214a49f214499f86b8a48f0f7c1a9523d836a366a82cc3511bff0dac1ae4dfd86e60d726f3c483090e42826e5c44f08a640da6d8d17308a241026cdc18502cd35a60bb81669ab34a8c3b84d35843e34d26a8c45304464b642154d4187c60d9269dc5ff0d7e1aaa5a0c451168134de1108d35842a342e93d816a90d317fc4344c9f857207025d7c71710fd2ea6193800296bf4a8c2154b598dfa49341ae4b4188562c4e95383348e7f085439f80e695ff0c9c3854877842205aa3eac4d30fa91d4e0fb875290d70554987412382aa048a42fc15516bd023e375808e90bb05545a04855855a2ea2429c32725cd212e376934c8fa31bb43e84843899e214a077c51701dd21062678c9e907b1bb45ac483388062bfa414c01516251f5e0ab87d690431bac5d7480f8dda379a401c6f5262d1ffe13982508f671bd496f433586460cd2332c6ed0cc9198e37686628cbf1bb432f465d8dda1972093c155024d04960aa81248253055409446d58dd21b52197c323065d0cce191833286630c8c19846618dda198235bc6eb0d6d0d66192835886bb0c941ae40af82b202ba055c159015517c637785f08223055c088410b82ae042a086c1570219043e0ab810e8d731bac35c46bd8dd61af235dc6eb0d751e8e3d987a28eb71ecc3ad47d3901e1ffa3d2c80f0fa51d96407876480071e9400147998f4a1e623a1c7a50e851cf63d2873c8e431e94390473b90061cea392c8030e491c7e401871e8fbf20f43ef47d9907a1f623fbc8550fed1fc642a87f08f9f21543e747fd90d61ff23d0c86b0f411fee43b87fa903f20cc421473990661ce240dc84b1051204642f88208e3b217c38e480b90ba2102404c85d103d162e40d858a8ad720442b54807901615aa402c8090ad51ebe403856a8f5b20142b543018f5e0c02386c7ad0601000e386800288570c9c215442f864e10ba09dc153027504f60a9813c815b0564056435f864a0d7a09fc153027d323e2048c8e982b155c60a4c2f8de230ba684c6f525c531be3798c6e986f058461b4bb382c22eca651c017194504be0af812e9a030ae497f431f855e0c7a096c159025920de288883699fb137c97e4cf582b64c62615cc27185503260b080c88187058406140c182c20302063c161018d03160b080c482570574095414f82b6053a0a5c15b029517e637b85f88bef1bdc2fb45f58dee17d208fc15f023d04660af81188237057c08d46cd8de61b32340c6f50d011b9637886e48cff1bd433f467d8dea19f233dc6f50cf505260ad8148829b056c0a646e38de21b8a370c6f10dc11b7e37886de8d971bcc36546c98de61b22363c6f30d8d1b1637986c4875305841d44b6b82be2daa673c2c525d11eae18087ab0f0321543c04ce38d5e1aaa3d8c3010ad64a343d847a78f4e0c0266ac3010f661ec260cc049016201ca418c0b10125078e2c5923d1061)))) (q (q (ReplayFast.packedGroup 6 0x1704610c36b06b5307e38781a898370c8c40e4c1986464b02606c04724952fa698e8d4c97cb004c60c4be398720e025f0d2eb1009078e0f18c1a971749f45aed26904292b862d481668fd3011c04245c996ba381a14dc047247d00b601685c9053635fc0da8d948b930a6c5708d7f0b1a0c9c2e485ef0fd2491440d8cad259217541e38d0300960f0c1e083e309da17a40ce868e8fd32b846bf85c90bde00ac368829b0fd22d760da8da08fd317bc015868517151726570829b1afe163c37a86f10b9216742cd87e90b9e1ac42e9802b1bb21b44706864f08f22f823f4cae1014a1b442bd85c90b361604016859d08da0c9c14d8d7f0dee1bcc3f48e0d1bb6113c65b88130ba20d223f4cae1064e0a6c6bf858f0dea1bc432784790fd206d46c94b3d814a1bdc3798c3318591726658829b95c235fc016829b1a862d74570802d1afe0a6c01585ef014a1ac459e8d430b1e1bc437a85c90c9e11e42ce859b1bb22f865a08d44967b37cc2cd8df6853700b46bf8ae1167a17245f086830b1a15ec2b98be31be617bc2ec83c705352f8e0168b3d0b3a166c6e68df71b2a0c8c4099279263a34fa5f0c02d10561e6440d86f50de2163c328823915c235fc6dc86f70de6491419182191b9a1a1c2ce8ac70bde37ca59ec5c915c235fc59e8b8b0d0a176c40d94169743206c2ec4b8b8b1e1bc437a864f08f2217259ec58d078e15ec5708683005a15cc14dc5070d061bcc18e831306160f0c025829b03822f9464a8c0c8b932b846bf802d0d0617246a19401064e1b4437985810af60c741898b3d1c1a1ac45c5859d1bb611b422781bd18052e2e70085ef271a175a59ec6f50de616042bd859f1b4231a410d935e8b931bdc37a8b3d0da202943588b5d0b3a166c6ec8d9d0646204c93c925f02ce17241984b5d805617bc37a86f3167e37cc2cf83271ba23664409927924be05ac19a8b5b843611243154b3d9bf20c9c59e4b3f805602942f78cc6967b204c9f388271c02176c2cd86b11c192b862c7858d0de61bc457086a31b152b86016857b0ae6141c383c7071ac921761938ca48fdf013404d4713864e1bd437986d1102a207493e80a510921e6494c863d085e10ac3058c95089238149bb82168dcf1ddc947402d805a35fa17dc3250e1500b601685ef0b1a3214379831d06260c2c14d82fb1b1606f46bd8d610b3606d43738d82805b00b41f1858d190a163c37b86f50de61bc4189830b00560a6c3f783af10ba1c4c57086d10d0e35cc6c38ac71842193a570c58d190a362a42ec6f70de60c741898c8d18f6174c0de8be68fdf1634642830b06260a6c01586f70de61ea46468c890d0a362a389c58d190a0c2c189829b005600b418e8c4307e2077c38981d51862362a389cd271a5e34b4368802b014a17bc3588d230b3634aa373c6b117d50d2692f833486831a145c5402d8b1a3214189830b053616346428341005a0bee2c68c850f510be60258782805b00b42b9830b0b1a052c64285910b1e1bdc37a86f10b0a16042bd831d183e077c0268095078a0f041f080b100c2004421d864f06d20e94373834905f206d499482fb1b411b9e3898c7485f71bc4368802b014a173c17d8bec805b1634642831d06260c2c065802d05361b9c3d487ef03be307a3f7c58d0b2216142bd831d061601341e0801107c201840ed92628e2731cc2ee8c788dcf1634642802d068301a468182f986260c740de830b05361bdc37887a917c22fb42ee8be680d3012c1ec83c0805b032c2c88585005a12a40348011009a4c32034c02d09520c4c185858d190a12ac14b80cb0b221bdc37986e70b0215ec18c800505f20d0421883c315c24afc67e806b00d2013c9a78477045a1ea4304859b0fde31d463b8c4517ba2d7459e85cf0566033c42e434185f20c4c185858d190a0a5c2c786f70dea1bcc18e8319088a13b41d787a90682166c11781bd0e262f8c5df8be717d22f7c5f5860f0b9a3812389ccbb0de6340c994934f167e1c4c6418e06967f1bdc0158c87167e311c0698d4a8e2717442e78c7c869337ac6ea837319e50d0637a86f306320c4c116862b0b410be6189830b0b1a321414b86f70b0a0c742ce801706821c4c95e80150192340c3d48bdd17ce2bbc6778ba0805b032c2c8858f088e110c1dd80110692032c2c8858f088e0eec00885850b0215cc1858b5b0b360be41f88367029a0eb401680fc85f3163c065859b0b22111c1dd86f10dea193c008858d190a1bdc18e831906260c2c62f829b037a1ea40c9825301fe4d3c6818bd517ce2f745d085a905f12d6e065858f16b6110aa1bc01f26ad50d601b85b7007150ce0de806ea8634c1c038542f88925032a16c4490665356e148926a8c7f371c93e9299103a1e6440a8849042a50b46ad836708f212cc31f8e10a85b086c37a86f32856383c3158629089217f421584871c2150ae6408dc6a8530c641858c4309520952994c31d06320c4c1858e09036a368a681d329036a06dc6815427909e21d436a542582aa0ac402d8d12a84704ec38c856aa8434e342ed4713863a0c64389541f82fe05c2959d2b327f15076113816898bf16142c08c5ea83705fc0b392b502e120960b892b110495066189830b0535505e1939244a82b4a341af541386e22fba642c6071909504623b84428f1f1e3c0d5540f83ae05c2a06d32d0665) (q (ReplayFast.packedGroup 6 0x11cc23b80cb0956181428f84468b9313a434045ad8732171a2c4c5910b8510f62828607065f0f0c0058444864314842938444863b01dc0388205018d0c4e85e844f217100ae0159390861700ac629429f80562d0a14ec02b25f108d60159304846700ac2c4416580560c8209ac2912041029614e8303053d01ae11a830d0465017e009811318bd00ae383802a805b06d40b2402b80d6029401585ad0de20c7418985c900be2fe42e7802d037a2ffc1d78794805b16b403580a50056017c01686b30d6a173c5fc831306160a5c378831d17da0704033806d03aa013c5848c4716c1017e09a832f0bfa017c1938e07103a1e6421e45c9984e00b609a832f0bfa017c1939245103a204c924879924be00b421e8e06805b01ac052802b0b5a00b437b86f51a862fe42f785cf034a4fe414893331a0a17041ec836b066236d221ec31306160a5c035805f0b5a1bd43788dbd05221c4c10c863919250cbe2d6806b014a00ac02f8327005a1bdc37a832f1c0a173c59f85c302ee20743b981671b390cbe2d6806b014a1ac46bf4319866e0f02035c05f0b5a04d437a86f306260c2c03585fd052e10f46de8e0505220cbc21e85ad026a01ac6de829100be17f4702831306160a5c37a83190d0a4a9494d8231189110f602f8327253a017c09a806b0bfa16b421e86b11b7e1a1434383270dea1bc42178479184a19522c2c3c707c60f0221ec7a906260c2c14b86f70de60c7464685df03b6308a197cc91064e1bd4378926b103a08e43cc8655042e11e43078b5e80d716b43688d8680bf04d42d6805f00d61804302843d065e1b44703443d8da23832197c05f026a01ac30285ad0b0a0a443588313061604d4035829700be18142d686f3063a06f45f586d10b9101ae02f85ad026a1bdc379831d06260c2c6fa94010bfa37dc14b8db90d620a44527832f191a162c27685df0bba205c3e48c7f184637cc0ef83f1174e378a02fc1350b5a029402f85fd0c0a37dc3588df480bf029401585ad0de20c74189830b00be37d42e782971b720a440de8bec80bf029409a85ad0dea1bc418c83130616180414b805f1b7a38141488c93045e1834625405f86260c2c09a82970c02029401585970b5a1bc418e8bf90b9e1ac49988e0d17da10f40e0805f00d6004240bc5ef1be916163688dc4887b04d42d6831906260c2c300843d019636fc6a982550532091462a457b80861c22035d2bd0b0a15ec03583e0826b04d46bf47958de232543438c0e8b034c1c03b41358b5a00b437b86f3063a0c4c1858135192a16042cc81bd052e264c52285cf149916062d68135192a1604342802b0b9e2fe41d886f1063a0c4c0de89bd17fa1e522c0c5ad026a3254379831d0616205c0ed858113d20ec45dc81ad0f29205e2d680a5026a325437b86f30bbe5064646458198562cf209ac5ad026a0c4c18582970f520cbe35886f3149e205a09ac31306160a5c2d6802d0dea1bcc378832f0c9e2ab4314821b026a37141488c0724d915ce1da8598826b1bc437a864f005a0c7418c830b0da22fe412981db026a0ec41d78abd0b310cbe189830b052e00b437a86f314462ab431386290892086c2d6832f0ae60a446038be88ae716042b98dc51b6a30cc5b48c091b750cbe2d6802d0dee1bd41918be90b160a443de8dc518661b446dd8d43065e1702604ccbd0969301e37883270646294c3688c5697d316b4641881d1b8a1e6410b4aad86260c2c14b85ad0de2383499886d114a6320a511c4790b5a1bd437886510472288c9988dbf264a37dc6218ded064a49aa511c6f5005a49ca429cc67066516b618e831906260c2c2d68da28c7f011c9ad45ad8b5a37bc1928e090c7e383c40e8773036a2fa231fc5ad1bde0c94511858b0f7a18fc5b493fb18e2377231fc313063a06f499485ad1bde0c942c592a3103a1e646e38dfb0dea1bc42c08573155a214c31f84b51c22301c31b8c0898e300b437a86f30c0250b43134aad9bf6214c65f4a238dea1bdc01685c302ee16b46f78325103a1dcc6d2932902cd18ae1ec8b828b5b00b437b86f50de60c7418c8313061616b470185c30b8232f40bb836b1bba0c8c40e858b0ee61ef419984491446383c315821b02d2368a511ccbd1bba11546a645ad990238242d685ef0056164c01686f70dea1bcc6e38c711c22196c31a86371c1e18a410d8b8b064e2ab451194291bf5320670485ef0dee1bd45618c8698e3371c2d685930dea1bc462186511bf608e41938853103a383c3cc942b042916b66e385ad188637ec1938853103a383c3cc8c811b8e1ea410b4b5b87e20f122d6cdc71c1217bc0158e11191216b431a863716b637ec193881d0b161e64951863e96b700b4638463f8dea1bcc2158b5b042916b66448e090bde00b437b86f515862b0440a8599102218042d68dfb06d636cc31f4c899c220c4c18582971c1217bc37b86f51c1e196c3d48c8a990f491440a8cad102216b41b583651a820fc45c681d51a5d3216191870a98fb260c4bd85cf12bd31ee2a482e1261131e62a482e10f6131de1118b8a98eb2054408937498e711e46a84c5f816200e2623c127188b04b461cc7150ead2fe66a18bf8986717bc6594c2d830205c2429c02d0dea1bcc2fe8852974f00b437b86f518592db60da81668c4b122c1238624964b2db45d380e1164930c61208214985b) (ReplayFast.packedGroup 6 0x112c23e842a95cb05840ae8311063636924acc59b0cce17022ebc59b0cce170a1a0c6d10d622b5204cc0990682175c572895895cf06d46ae4ae58afa0c443668d7d02b60c6c2f78d7918ba35740de81b5126525662eb83410aea0c2495e45e784de135498945d78bce0d060ad8575061236242eb86e306821a243438b9486830d045c245d782b635f46c4857d06221b2c04c8b4519962e4c5c485110d160a9c5ce85d7051e056c0b08ae703f225640a883010eb2049c02a80572841175e0af815b163e09841378b81260a2e6a04cc15b0622161c2be831b01321b2c6c485f9170e2e443448b968133179c04c8b450aea0c2437286030bae1abc95d45d79afa056c0b08587063617e457286cf02ba179441688270baa175c1e38057035a01d467f45e7862215f46464099862215f45a38c8d0b0e0c6c2fc83e302c2056c5728b970d2a179c5bc80992649179e3678d7d038e0f8c2f3882d104e17541e383bc968f15d418486af26652d160ad815d0b0e0c6c5a285f916912d160ad815d168e2d142ba830926522d2c3448d8926671a9c95ed2bd0dc94cc60e38092a653056c0ae8d7d0bde35e448383110afa1b2c3668c5d19194c960408d0e991b172c646530d90b21992927d24f0cc9071602781c4a613191437253058aea0c2432386e4a5f30c6c18481daa5bb013c05752bf8b961ab262ec57506121a5462e86e4a57b180c95dc5cb0d554a9e2c3831b0bf109263d3879f04914a9640287f709214a7e376826f09aa2f84331529d8b764bd294dc7150e194a4e06f8261267a04fa939c311063606f2931c3d9002e01a41e1829d069d495600585cb0a0a2e9c21f8527248f34b41194d3b8a4234ea6e5c525260d34ae1b584791a5536c66e58db0a47f14945a147058e0a10b28e9c32706463ac2708c1b302cd36b6193832323f133ae02392dc99b736b4675817f19b536b60be81851b59383e0ea85e89b3f37041108d9e9c1b133430586609c13131429f856a9c0f03149d380c69c0b08140644e0388d211ac1194b19836a2c62700c36708220da26fdc1191bf31374271843e9bef0afc1164df58786103c1e24df3802a0d326f8cc1509ba03cc182811a9b370ddc0c28d9b0b5e37be408876a9bdb104c97a4deb87160d9a6f1c1bf1335377622883330f764a646e34ddb8aba1b826ecc017248d37561ec83be9ba3172c9d44dcd870e0d425f4c40f0c0e0c84303938317d211126e3c45108593716009925496770c8c59d4dbf858e14a429692bb06a536f62a683c29b7749146dcccad171936d6193929e9b670e242ce85c49b4b06f403a4da383b6024a6d0c1b902cd10a61af9297085136760b0815f002600e26ccc16102ba0c4418d94329b2b121412092929b270dcc5f74d8b82c2056c04a4ce999d20dd46f84d87a55a0d6a6b2c16102b6354e1f880949a174ad40b34b238082011c687804519fe0c4418d81bd164530466b7837319ad2c8e0b0815b02ba01d41d780949633342c10b4b11843e2c8a587c15b02be032c6084b0d848236aa582c00110392b7e092813b0eba1d4256dc58302c205742be815f1aa633fc0098b1915be2b6c69880d1019e2c3458284770c3e188c3048b0f162209bc26a82b50a3a049c6b58cd71aba1d546b292eb030a19926b0c74926b92d362a482e102792c6658c8d30966b0ad435c4b199aa635ac6ae8b4d02be057458c83170622358406a822d1669358619987bf0e7a036410f8d66969b2d346b04d838b36199c2e34b4d99fe004c5a68d7f803a335a5a6cd5d062e057418d8d6503222d326bdc2d1060135ce92f92790666034c0b44d6581a2033c4294d619ad6354e00b8cfe99cb0ddc1b88ce4992b105464a4d4d86461c226a5c5250261070e1c98364837f06fc18781c29a8b00f401b84d9083e08ca25fc26f09aa043c9aa80ac897712fc2b784ba9a8701f416e813e9a83101c28988049a7f09bc3304d2f8aba053a696c4df09ae0d9a695c42b254e0cca693c2ef0aaa19343724d23809a0fc41e04d058bf64bd4210803a9a07013404b4cf389b619ea677c4850855331e22a833301b21cf43df4cbf882617d265ec3ad06cd32ee17a855d029932de29186ca99670bbc3714cb186e64dfa64ac1ff011a0312649c54f0d421b82648c2f318a5323635386ad0bfe1b32645c36506d2310e2a58c429913155c9f54c878a5e04c2641c09f004d32068e98373239531fe3e0880926e931c6293823298af15643714c5586e60cc2629c5590dc900a608380289897139c9f44c498a9a154c22347ab8a0a4e0a0c3c7ab030d310e26c830a98670aec9834c2b87ae0e1c1194c2785da03e42ab814e984b080c15c8164984711541994c0f97fe0cd2604c3c70669301e023800297ff4a9c2164bfd878e01c2312c3250c492fe6209820125e92fb61b885af06b61f244114beb883a17d23a1c557029103a6074835f0e861f2a5f4c4d71773154c1194ba78a0a0f0a5b4c0490162004c5f28b6180e22d0e1629306967f01342e583c2967b19249d14b0989b619fa556c0cb0956181422147b385021eca511c0cf0992043240bc0f102351ea6134860d0cc11c4e2aa87128f2b155c07c82ed02951c4e177864d0dc11c1e16386ca8def13a4141811e8deb0834064465589d2137432a46f389b2139c07f46f189d2046a2dbc5b70b311ad608d811f1706))) (q (ReplayFast.packedGroup 6 0xf141e08e3b09f213fc1ea878304663e2424b93e7048e08c2244c4490646163c22a927d24d21224309468d83a2507a309c44327d211d47b444898646112468684550b161f24025858f0b1a12249f4844509f213fc346823307aa184c1e0468d89323d82309c47907c60d7c7b64489864649f4934847526cd0f269aa8fb2844b3dbc7c7848900960c8c2c6858b16761ef41e3833315e60f041b584f909fe0fa41128d291c7108962448323248a4b24025858d16760f1c1e083e915e613fc27c84ed174e0c8c93e9269065216842d182251a4a08cc6598ff320023e1c9b78fd2844b2cec191858b0f7a0ccc201927d103e4e241e48221044e08947bb86b10d1a184c37486d10da613443318d1b17c138e6119849506cd3476025858f0b1a4bc428283c51bea15641fb448980960c8c2c6858b16761ef41e3833315e60f0427c84ff07ee15fc20a84891fd20dcc68e8e3a8913012c2c68b3b078e2bcc27c83230b161ef419983290b42168c2448fe706e638e468ec01316c32d8403944898096163459d83c707820f8c57984f90646162c3de833308061f2493e881f0652163c9c483c90442089c1128fcd06be122423c93e928211226025858d07820f8c5d3836f06be2de42448d1d1a363f5c38b86b10c2621643314cb3894e012c2c7858d15e60f045d384f909fe0fa4119866d0c9e32cc32953f5a7220d9a999c48316bd3fce1c7849d06cd3dbe9fa93331fe63dbc9c48ff09edf089c7b753f5a6663eb29dbc4ed18114c1628f8527078533160bf824702e64edc6624d0d9a521154686528da60a4a347f95305889e4c127b6cfe908aa3db29f4c0cb1ec14f9e80184551ee94c561af83e3262a0f129e3d3f506651e0e06585910f052fa62828ba717d20f129a7d34f1f894e9e19193a725814ea628f8232a74f20743858773033e059a9c8c47916bd30c61c9836688eb0884618447388ea15dc239538d84822e2a9c4c32324fa207459d881f0ee6185c2e9816a9bab375440e537785222c629b3c4551ed14d8e30a847904724d7e32c8652a6ab11547b2534f88aa3d9a999c04b25794cc627687bd181330241e1532987b608ca992c50701314c4e62183c4a60b11547b752f1809614145d383db1ba14b0e2d185a0a57b163495d4c0f87820f141e384ed181d4aee6da8b3b09da0f1c1e1529f88aa089c191927d103a2cec39c8773078e4a4e06d931d024206b403b528d889e11447b943cf82b20f3a2b0c1570ac131e63748c78a4cb055c9494b5f864e2d7a3c4c3230f112d5e2678b569697055c5a5471182b21c422f3c1570bcd1ad627186b498f7054c63d52638a3650923eac1570fa91d4e376875297270b3c5c9479f84be1e7a921c157253d382602592629bb70ff47044d4182b23502615c385185531ae1918c6a9097055c4254c39881e30e26eac325000536fe2cf8dbe9447099c51145ad8b3a16b262fc01318bd31862cf938896f30c946304b3589aa2de20cbc51d166906560cb8315032934fe26a8d3e9aa701346a94da58196490a6c2c04b1ba9205e13a8816974f172c5d34d65836e4fe221ec5cb0879208628e882090070a0440147ff85d61ffa697c04d1ac933e617a8dda99ef0bd469747b389ca1eca2e4c2830b912cf626d8b3c8deb108437a46f185061bc2649c2e919251c1e296870698df14c46374ccba762120c9464c8d84fe046a62ec415018930e62bc857f08220d3c1a6859f08e13046183831504a12f762298db4973b32b43bc4b9b89a216943314b9783f607625cac15704ce4bc25c9c2a304ba1c325c8c1fd17130bac0ec4b87862a2e16187822c8f3f0b7c26480e30c7605b4125c10f04961e7c3a24b8188220f025bcc26f0cc52d5e068811108ba20343a34b558e92043a5a5c4d504de4d8a388c1f9081a1c421e7c40700ae0f3c3d74b4999f21b4467b4afd82b6057c00380fc95e7012c1e14ae7a48a49246754add8c0a129c2234ad7844634c23e1c637192d158626a936684631b44320409981322b9c6be409986220c6c0de809882a31fec3a840998462013c0a8815d013205845778af715ba14f42b08511054e049c34187510ff613da118c15d02a20c6c18881c11afa33fc0db816115de2bdc2b0868315ba0a9c28880990a7a057c56b83170b9613dc400875b024a033c0688aed15e64f1c118456182c20c442be86cb1b121a2457e4151813235f40b0815f02a21584002804b009a2d2467f8d0f19ae06dc1e5807d00fe00e46b593f906d604e43c387c31add15861e3816102ba0c442be831b06120f0c1df85cb0d96362462b8da51afa05840ae8311063633fc0e08057036e15845aa868516ad2d26025804d19fe027c68741519afa2b9c18d8311037a054258fc127053730e4057415181320a6c67f8045163e05444ca9264968f007c5ee4b1f853633fc0228b47163e4fe43c689ad0e112d1e4d680451a1e01f4959429b82c2056c0ae804f1946012c6b5806f0646004c5a28d531a1e01f414d4b459ad6160c2c38c11074a2b6a0a8c0990a7a0b4c6be8cff008a0544687813d0ebe1ff42258b1f2586069a58fc04d02c2056c998444b8a1e1a2427b415199fe011404c853d1afa01f405181a70f1a1e1495188270bb61a240a885cb1b1105466c48ccb062e0544188831b06121abc28786ab09ee17fc30386030ff636046bb8d850f5a) (q (ReplayFast.packedGroup 6 0x1f04065843500da0274012836b06ea0d3490247c1a44e06141ba835b18fe48b238dc00b0b1a0f041f18af3000e3324065843500da0274012836b06ea0d34890402586b61f0438d9279004e00948028185209e041c8594cc9864a476c1108cc9251a48928edd1dd2102476a729c59d224a16748868221251a448a5f7c00b173a163457983c11ca60f8c003806d0116507421a83250b420d341b58beea83b51048c24e538b3a43b26eece7f0b1a2bcc7378ddd001616341e083e3064a001c2d088151026493493c8e53086a3082729cec71c9e3a740bf941c9bbb167473a4b9d864a394c6ee8b9ca87b0dcca14529f864a162a5cecb9d1cfe001c005943d253e393c0658e40a87b0884003800b253e2e2c1208e46973b3ab45ce8e489ca739bc6eec37300161634a2183c0998f089c40cc107198d1c867b8800b0b1a0f041f188190b36167c39092f1285239d41ba912097ff0c94744943d22dd1c8640c8f71001616341e0859b07c62bcc97894450b1a2bcc2768bff1ca60dcc6ee87209ca73b441b88ddd1ca52ffe005858d07820f8c1928d930b1a2bcc276832528920dc45ff845118ea51560bf8e46a893002c95e84511ca1511627683251b2636d42288e44a5e31634a28481996c22062840c375030a31fc1ad472180160f041f1806d210202741ba81850e412066005858d07820f8c57984ed10324bc41928bef0b1a2bcc276800706d636d4224834d224a1634a229022984330841a652f1a5e250a61928beea5e30dac6da800708920d346d85005800e002c0be93612892009a40cc58d15e613b400583c107c60c940058819257a162c22887c928aa39527eec3291b613dc60148f9695c3162c92288130f7a206c93c8ae1066138ce97885d88fc7087c80287e2805351942cf859b0b1a518ca1483c71ee25184a2c8fcb1fba3dac7198fdb043e061406581691efe00a43b55459a8b25192a33c32527e551862cf94611f5133260c2837519914c9e1229326a8cb08942c68b6128520f647ca5429800e002c1e0806d082a031c18e830f2851518e5b0859f1f2a2d84a2cd459078e0c949f9859b1f355186192859b27e63eba7b8c3c7064a167c7b88fa91f963dac7ef945f843e4a327b8c3250b364cb49d08f7106695166005858d07822bcc2a694359a3601b6003800b00e601c4162806c9bf31f24a264c6b88a2087c635442988a210a25b0cb610016163c2c680b128a25164a2380cd286a057ca2e83c507e637e47ea545d875e2e825b0c0070b1a517403483d915e61534a2f8b6118720fda5b0c06907b22bcc2a6800716c1517e003800b1b3151761128f9490cb1e644324b6189f210d45b08233073637caa2dc1b51a695166005858d01625144a23943502be03ac089809507e63f52a1ac00728695146058800700162bcca288b689ab33564a0e4c2386e6308aa2bc773283951561b9835aa8a711549164cc786e6331aa1ec37517dd3236646803a80531c740144ba1801650f23dccba10f712e76003800b253d17a62f48b9d283d51462928070a87b02c4a1e85510129513e14f8c5ea87b002ca1e4ae195c21762014c375030a00a2a26c48506bd10a62428428a8970c9c2429250a89306b404e8072a88f0f642d0544588a62bcc276842d0fc61cdc93c9293800e002c11392929813113c95e442980160d7c21487c109da497c6045443864a0f8c5f75441a30e0c9400588151b7649340e3835b01260dd40588e8ca87f0f8c9e35331a66236d2a1ec0b124b60254a1dc2f1029550b62288c0f801616346074bed8bde0dc42c6937517da208c1f187bd285a0f02a1cc48506b950ce00592bca85b0f1c9d0542b83fa077aa12c20503793dc62288f7080db4c1c0369424a8534c1c03294258a4a2bcaa10c4d708dd50662b68577096d505e03780730a5e4c1aa08c4a906cd50060258fd504660fa41e053fb840e083403953e9878a0f042a585210a0d4f9e1f78fd4a76f001c1c9803ca71b0afc0de536782ba0584037535589ae11da9a7c2b7045d31e60a98c788d1f1ac4347532982d6176c978c81b0ed94b26191940ca51b204c802d27925b133260b48cc906b5214e1b98852a0070dcc3c450018b1e163432686ad0d463fa615e92d09faf0b8c0b24fd587aa4ca27e6c4a106d12d8602583d5078210545b04bb9809610ec24b83c307b62ee261fc58f092a34b42214bb980962df61e28df517712dee2bc857f08ed2cce61f8b7b01c22cca59bc55102912c7658e8b7d01be2cda58ec0e501c62c727c3c071058a01ca7bac4431eea111a7bbc4f908893dce0ff80c6996732cc7b9821f1fa93dd628f84769edf12547b6c38f06cd0cb60da832c9c7305a45aecb5d0edd34a617986e29a3b148c3624d1b882a0fda686c55307ed32ce11082271ed12ffe5ff83328f0749e492f880b02d20ccc2d586148c831efc309c77325b10f26191858b0f7a0f22244c2810d010f262c693b717b9089611283c9269e4a3424484490646163c3098f7324fa21343208cb30885190623c84a70952400c7c482470c8208c436792f12009184e22483230b1e115493e9269109a184c23c84a709523dd47b082470c8208c436792f11eed12269a78d1d08920c8c2c78489200a49f42c5884d0f921e0c2218f731967032c7ea8f8917c3087c9c647839fd2012c686858d08f20d7c1ae83e306e6) (ReplayFast.packedGroup 6 0x168639b879081d7009400581bf0b4243dc11190f508a616340db80eb17b939fe2cf90ec984337e40228bb9064a3b5c2d18e7f18413b5e5dc8df9064a3b5c879837128193b5e19284511cfe40fc1e593f29cff0ca42288db10b3640f26fccbb9004a3c0a6c5c20918b933ae228844f2109338e10392f4998f11442278ef898ab50fca164c218b1a002c92c8003078e1fac9d783c297730c9494f93ff17712ffe99a887297730094192881324f23bac6048f1096c3087c77c4b19864a4ffc78746419df230247ad432d9dea30247ab40eb978e13b41a183c2805311d49428bee804b00a42cf859d18420092014c029065a4432012c355288e0092014c0eb18420cb40148355004a0f1c89290230446190239cc797042d19062c7858d21da448c58c9377036a0a1c89493290a0a338a075c32d01d6447a196c739065a032c320802906aa2d848109117211a43ac6638e728e7319040148325008e4a8439c87090f1a1dc45dc8bff08aa49641e3929321d52ffe8f49167036a33ac8d14bb9864a011c384878d206a417c0da8ceb21f90cb65dc8641005203ac1aa8b61004a477c8b0905b1d520f1c113845506e60cb48ee4bb981d600a4320913b064a011c384877122c2416c98e81b523b92e860058ba1078920661b8858d0f921ef46c5464180520d54610802516c20f1c5dc80cb17fe190480e82231031190611083250c82115419a92590f7e1dcc3cc931d034249c2320ce432056190462a4bffa1ee40b48a38e7f18124cdc62a4bb980520d546108025078e2d8407583251bf22ee49968bfe977308841928bb90f7e1dcc3cc816b24e2394e0d080029bf34624765922d18aa1efc3b98c0920fd3676120928e9a374a0462d4819a112206473748258bde060441285ae97ff03ac1aa802516c20f1c62a8e8c97730cd462a84551c9d206e3b98c5a8f830f1c949406d844e4e22014c59b00521f0403683c71036394c8b7481b8f8201b41e3802928ce166c87947c18b3600a4075916d230a461c2f78355064a2ffc01283c727e500a65dc80291036408c891910d0bde1f0240dcd9d00db0d542c6800b15e60f04012806d09fe01ec68d4029977203ac01491c923f617bc83387c1836a0d546048bff0eda009440d934c805303ac01487c11b3b0f1ca33402986aa36740144c5b843e05a25dcc59b06aa3b5c6108f71004a44842cd91130b362ee42828df922892ee600580071b323f74065859b064a163c2c683c507c60fcc7ea8461087e11e45dc8c5b16f237f47334fdd87b6032c2c7858d001651741e283f31fb93326138822c97730d5403d8025078e163400583c507c60fcc658859b0b1e16346768ed51faa2ee46644fdd9faa118421f84dd289d3b5e2cd80eb226d394e72993a121d9394e192932c9bf3450463f90289bbb011c0da92569b3b0c942c6800b180e364e1b887cb0f7e362e1ad858527413326230843e97ff0c941f28c07106a383a075c58d17fe03aa390c4ed19c6185a075c0eb224603ac87680eb221a0c94a2f842506aa16340038cc900d20f6461c8af30e42153403d83f6999303ac8114ca5a412166c9014c7f843e4dda610c325181f011c3854c09843e4b625ffc06907b20f8c57984ed064a001c40a8db5249a11246104bef82fe2fba5a0d291085d1eee3dd906d0b3a420a3ddc59b0b3e41a23dbc0b1006d1cf6058806e8793037406640eb8b1a0f24579800b078215341aa80eb00f650d21e4c3c9288e168c1e3835501d61edc5ff8451168250b419a848309020f8c3df87bb0e7a4a6440f90eb1b8e4f1c1b690f70446036c06c86150a22490a5ffc35501d60f243db901c97df09040b94bed820a039a3dbc3c7064a1edc2288335180e1efa3dbd02d20422fb4815471b8016000c214c7cb0fd64c521e4c59b06aa03ac1e383c906e2002c95e845120510f2619887b7249a0f941ad40eb804a3dc4005858d07921c6c2cd8429078a2fbc1b58bff001603aa5f7c3c717dd03ae058925b18be0254178855101d6052a214c59b078e0f8c214937f17ff0dcc1b894488853166c1f183c726fe02c41f983e307b20f1c003858d06d60dc46ce803b1faa05dc02f842918d6512c80a442986e24ecc214905c8e370f2401283c7064a002c2c68b6117fe0f14276871b265e0c941ab8ca497ff0f1c1f1871b9962002c38d8bff18123b5a5ffcbed1676114472a4bed889e08849c4471b9d5a113c59d43c9804a0f1c1928f710792166c38d8bed265d2fbe192932e97db0dcc5f0c3711d1d1c6e1e3832500161634058871b078a362c04a855128ba3f5402f836b265d1c6e2cd871b07c60f1c9bf471b87e60f8c192836b06e236747ea805f0b1637e485243c9804a0f1c5b083c906e60cc43db924d06b63f741f18c0e8793002c748844f07923912012c3251ee2002c2c683c107c61c8438d859b0b3e1f045f692f117de032c036809d1cea00941ba91cb20d243245f091aa97df3ac48fc908123f52fb6005858d07820f8ca288bfe8f83166c005858d07820f8c3e092f117da032c036809d17de0dcc0124bef801616341e083e31cf60dc4a144bed801616341e083e3287a3b24763800b17da05fc74e47c18b36002c2c683c107c60c94a288d930f812e768b18181229d1f0619294131d1d1c6e3908f71001616341e083e315e60c940038b61173a37745f78e530e36))))) (q (q (q (ReplayFast.packedGroup 6 0x2564a34c5c728cf082c2fc5465890610aaa31c143012951862fe86670c4d517e10480c690cb155436f478f83aa1b443c7469190ca1a42a20c3c9288e51029f2c17727c9511e9029446a8bb08b413e8626a8b309cc129545185ea1b929d7c62f0c524c149d7544f807a00e41048192962711441e083c5078e13b45894dc797764a3a589cb131b8d512e3ad8126a893041c07354478f7e40aa8edc2410522476aa22c00f27fd510e3fa84929ca71dcc3cc816b1ca6085aa20c7bf1bf150fe1488cc2a64b0c242be831105324c929e9c7990522085a9d7c4e108dd4cbe102938c9c6738cc0b3525ba62219826dcc5550dc51efe92d8db9084a401c19187bf275e44623dfc323094e4f4c1b487bf07e24cba9e9c053001e129c302836906ce16641b583b927a60ccaa1ec24524e1496e92d8db9222150ce33393f50c5214a423747b7800e1eda5aecb5d18b5496e90294329b7350cc6dc925a98131dcc6045433a8664082a1cc221171550d61f88368a867496c80f8323036a21de0e89245102a204c924923724f2069443b8174a397472c327542f8cce25642e3820b26f150b631382c304594aee228800b257508c693e884d0461496e92d901ca8530a4474a541d8a560c72a09c5cb0789503e2bc8571082e141c1df540d8bfa4fd2a01c5bf1a11500638c8880a7ff172c96b53f58cce18b2989cd2f07e24c4c691528188a24a029f9c6670c9d496e902925aa76718b431486bf08dd0e361c685f8a4b743c492d90eaa75f43f4949c815048e48dca01525b801e014c92983232526496a9bfc29122154dbe1f881c2a393194c32791c906d14cc617486e4a65f301c7c9531d8c5e189c962c27d16114a862e592a0a53f2c243165293801e014c1918605094e16641b3836906d60ee4a17843ea4e342641209108a4b743e47ee90fb048a356a929c5cb0c0e1662309c24124a5014e01280530c2640928bfd011019641c2029c613004a44bc01280530c263774228858d22fe496c887517f804a184c8774ddda122032c8954be5844645fa309c61317ca4082610c17f26612f963098053240a401a309cbe520562f9480e80531a1637743098c209bbb2f9494f4613889e0884309928097cb48140298df917ca36e610f8323251935361798c5697cb48140298fdc8f6b05fc62d4783850e08623bcc24124f51dde6ce81d71b721de2029c053004a43bc0298c85008e4af47c746f986ee1e2211fc6630f6a0e02112d2c50bb1036e0da81a680a70094029910f01b6011c99740db80a640843bb8455044e0c8c38486f924ae49643b88737078e036c949805b1e0d03667238be51ddd014e3bb82251a9a0c8c06c84750f2e1cec3de8709008e014a06cc2251a9a036402392bd1f2103663bb822106461c2437c92570ee21e5c422873702d2085c10a936f203e07bc152823f08aa1e0c06c86170c2a1bac2f34d4d804a44ba112c7771bba4dfc11092710e761ef46a680538c124af498e805304494eb608380d8a6ff4dfc9c4c2411a6f06d469b537f804a44026eec221064637726f7cdef26e94dde0c28c5aa69b07540d553379a720c02998cbbb281d40161fa83ed04652fbe2568ae187ea0da23bbd3310eee401457091148eef0c8c99b877717dd4cde12083231842087c5c5525586d238042c783ef24a94cc6191802522024af46078f90a65f4af47c9531da57a3d8a98ac30703794bc612086e6879f146c1e74225844a3b6a96cc3230796010c92c47b98f720cd295ec58d0016451a570c1b515c243f2950d2910a0613f4a00529fa03a06d480f8ae182fe0744570529786464962948c3c527ce0f0a942c39106cd451e6979146a5031fac3df93ad066548162288323240a3bfa92dd25b0ee23022938c77125b1496e0059330a40b0dac9fa5203839e1bfa8edc1d10dfd472e32991c985de315a645c3af1915468e1228230a2cf0c8c60751479a460fc41b2931306d144ee8b080cb213d425e891859f228d424e229842ca0cf0b9c0a55015840e17da803d111019642322f4c5ef0bd1401688b859b22253f7687880cb2111206e40d881c9ee344ec06590969e63447c065908e994b32942cf859d24653c4e36686a48fe718c43f94eff88a2503277ad1370196424a76bcb352696043a6fcd13901964252685d0270196401a610d0290b3640b2036c0451e0d009617d806d004a2ee60228f02963306dc0d4481988aa4962196d1890b3e45b2036c06d004a0cb45dc8c211a150cb6012832d18423c1a196c025065a0c941108641251a3c42320c0450366495a196c025064a0cb46638f130b3e3c22196cc21004a002c19688190efa2fbc782432d8c821dc419646419e26166c58c432d865a166c3204dd5a3f6167c9164d0b9e66032c77f47698ab6052a075cbef02fe1dd493c8c5a80a7089c22a80db00a60cd2036c06d01d643aa036c06d01d600946858c21064a3cdc0da8ef10ed24c72685c3251a1601146ea4d0b9e62167c79c4cef82fe3842663c0450e152b86685941e80db03ac036859b15c250ca62ac22723d12b86228844f20c101b6a19806d01d60c94228905d206a417c0d983cb15c101b60758c550b3601b262ac02501d63152036c025198e3bc478c8f3700da3ce262acef108a23cd41b88c549843011417d4bdda8724a5c67740eb984237e45dc8e7f203a01ac876859d01d5) (q (ReplayFast.packedGroup 6 0xdac1ac87c724d24a6410c94c503311c066ba857d0b0611c4380821924ba0a1c69e8099075e0d4a380c31106121e5c9518dc9033110be6ba870506aa057c0ad85830aea12d40808de919e2002c11c80190b960f1427681990fd61e6410a8ad71b010666217842d0906382c2298d46803300640cc800d1b85066600c831702c20c6c0af8199002a00dc01c839d03250666953816102b6066497c809283332b8c0cc8317063606442eb4199862e0c6c0cc85830e0a0d542c383ab0aea0c240f083f70e021c1456d8cd106ea348256dc70519d2161c1aa8ae30032160c1d5859f19e2056c0af8d8d288a002407e835108f2112456d4ae38e0a0d546704adb87ca505200cccf10e0a0d546d480191bd11c063808d1719a234840c08bad174617845d540198b0e160c382835518b20e8c6788da9062e05840ad831b02be03ec07e8d7f032600fc5bb8ae302c2057c01f8adb009e0062571c35516ee0c6c2c8864d064a0044026900117120eec5718c749aff057c67885870b061c141aa8c5907460c5c0b0831b27fe00240c9803916ee239c4588d7f12d931660af815b19e236a407e847901f608e4333859b0e0a0d542c1858727fe00246e783a518b2358a6e7c009062e058418d815f007206442e34da98e0a0d54012944519c3160c2ba831702b60c240af84b504a6040263acdcf19c236a46e9818118e91c166ba8de50e0a003c6e180d71ad537a62c1857502b6057c9e04de59aea056c0af80fd08f23794188830905291c163828d309bcb02642768b230fcd1c166ba8d6f1b02114c193831106120a546978099161613b43824dc989da530a6e1ccf11b1b172c4344cf18aea4c9262cc16102be00dc01c817706d6333a5c7c1cf25812dfe5c78c5901c22dfa5c7c0e301be2e3a5bbccf116ee3722692c241048e370a678cb771b9e0dd46704ad98046008456c4c1786462b9a5bacc17160201fc5ba4ce58322171240cc323103132761088174985306140c08d8c8e0305840ad87009617011c6874ae396ee0c6c2c392f50652160c1d28cf115c62c2c69083e51bc92dde6728ced06e63792571c5870652160c1d28ce50bde2c2c61485e319391c065bb87011606020c571470182c2056c3804cf18b0e15d41fb83290b060e946928cf11bd20dcc1f28b0aa98b13b41438098a9870a5404c54c184fe04baa5fc553097152f633f8b092977138422152df8d8e32dc96f86caa97313742718442a96f082406454b5852243aaa59c4d70a5208caa58c305060608b2a57c2ed01fe0522a56c0ff029552ae13d811aa71711bc9c5847097c7134401085ab17c602b2286c50d29531ebca53c7fd09ed52961ab8380a947528437dd4a3002106260c486fb10b5528e46a819d11b152864718010a93f08140dd549d884e13d2436c19d126d1e76436879d0455526e49f8010a90f01946435341a6821992a3ec421290d4efe160822ca7630b0409852df88ca5212926c17f06e20d6c3e592b1280d3f5e16e813c966709c47eb4225909248dc926848304864b7c9d841a7844a069a58ecb1d1665491e92383f6a3734c14a3e51ad88264fb2826d04d235246b42299048a09b46e49df904ca373115422891b8a9334bcc2835497897612e426c83648ed3024c3b48096a92b0a8ca46549388424bd2a48c5310261523e31c90a8a91b09943d3548b861e4c1aa44c55b01160522a43c20d018952163008444a9070bac1008164a903139433d547f8c02119c221547d89ae2df2a3dc51f09ae152c1195461a8c20d42a3cc5cf14e951de2e0820b032151d61768252a8e737d498d83c4999318a432982c1199151c615b822ca8db310c1eb829f078951ae2aa86aca8c30d4c6218444a88f01ac4f7540f8b2209e413e85c6a7eb27d44fd835713fd4f96161822e98e30d441a784d718e14f1e0dc899698cf319c198531387b20d3a965c9df1312173c4f352bb836a506a948c04718414a2e0218dc6a4d70a44741526580963c0a92fc3230669495616c9264a28f1044a07502fa4aa1eaa77fc04b252139fe192870896af145c5ab47e7864e1f9a388c6ef0e2131ee3748c7a9b6b01349894ca99cfe43da5f4c5cb17d131862cd94608273005409c48778c023182405c01325951cde12b89c28e370ae414a4659883a4ee22f2c41d27d90dbe2a98656834301348a340d783420dbc88c9447221e120c810845108561f9492680d70b96002c405835e86df035c2e58053001e4b5a0d0c36f203a407ca23902501ae172c029800f06464b5c81784830e364a2c0d0887680bf0e8402f436f81ae172c95d436da49a48dc1ad93e502e10cd612088150e1649ac91b81a302e9035ea238659226a40c422883231dfe2d7c4098db5248a0dbc1b6835709021cdc92f8cad01ae0cd428684f70ff61eb437786e90bc92c4e9e3880b87c62c4a32cd44727ea443ca35845100a6002c19192bb0b2644542c5881316be36d43de880b08f2120c2768335066644641e3836b06e20efc88991cb285e19646549116a7eb51aca36947118360a443cc8217043e088c10d845100a6109419483231dfe2d7c1b8848327e9035e0aa80d6a7eb164c87b90f927ea43ca06bc15701ad51c6a359447225e31fc877546f89ae194aa36d2bb28d70c8c9229249203e4084148902b03a206940da901ca867155469453f58cce4fd4a1984df0afe) (ReplayFast.packedGroup 6 0x257c5b98b770de6194c4c88b470c72038c2d390cd1cd6366c8544b7786ce139c46a84e5136609bc1c883691a5a268c260857f001e09c45bb80dd01fa0bb4129863316fa227c00e810f269221647068d3f136e18249f24b7d81162e140634b778b2e095c12882ef0c9d2dce0ca895f11aa26cc4d185970b222634316860f01a62d64820818521052d1e27388d509ca26cc4d38597001e1bcc32989910c72038c8704afb8b2a068257cc19512be16ac0118af79d3e3b541218eaa95e309b42d3866295df07b46bd485f898215fc0ab847910be033c0688bcb178e2f045e6853709c21bbc2b58805179e1d6c99a92eb0f9e09bc2d281271736013c578810f09160e0242fc4c10afe2be400d885f18162bdc37780c70192013c43585430a7e2dcc0458bfa90bf006c260857f02ae14dc699885f0ad6013c3ad80c9106e2d1c5774af98982055c57c853715f615ac17e80ec95f71d6c99a88370222099c5df4af989822f2c13380ec95eb07e40564af182ae006c0648af515e22bdc288853715f21bb43d792cd024a033c5e0801f15d92be65fb801f15f52bde5f9801f15ed2bc657c8bf5081a2bc257cc01f08122be257acbf1003e2bd25bac54d02c9021607e810309c602125b7c00f004a16623f2c7930fca49d25aec53105924c1a5accb591d0e3a441118e4496b32d6475682271c912d66110821f1ca92d267698e8f04423aaa5a2c40f072a0d3a59fc553069e103c58d4b338c02119c00c4b29a27e0a4488846fb8df6528441e8a488df72ca437d819d107a26ca594c8d9107a278a592ca1700212c8e2e581a080330064221417182e20d7e956835e94ab29542cc40198032518258dc01918e12c3600c94b296170064a414b01803246e2575c01928e52b9600c8b7c95c70064a3d4adb80322cca40cc01928d91f9e00c92468f130064645478380324012380c01925411be600c902e8b07006477f457580322fa21acc0191fa90c6e00c93e6862f0064701431180323822185c0191a890c2600c8c42853f0064612429d803230aa015c0190055095600c830a8467006414f41e180320a720cdc0192635059600c823282c300640b2415f80320da42a68e01088630fc9d4415d80ce3812042c275023d0066042815d02c2328c67f804500320bec6b7415b802a4d0a09cc5cb0f56141400583c48133181c21f401983c2021400c85830aea0c44184829501321c0409c8359264504e60af808502c204e418b831b03361c041888309052a026400c81e104aa160c2ba86f902b60d6628284b882b70d640ad4701810a15d418481e10dc234bc0ae81611946006418b825502be04e45ac831b03be343c6b181cf1a4a2c0460e8cff013e2d221acc35916b11be65758ced19b205fc66e415b96b2056c0af8b2486b30d6407280e316350d665ac815b02be2ca406f8b6e83c30c24188829501322c8c276808506b216742c183170b3e1a042c7801904a2194c23c81e10fce35d22c3c8ab02da228a1acc35903c3006418b830904a20c6c37c81e103b61e0a0f0c58703c11be630285750612129c32b87010dc5161e2c3857506aa1be21acc3090aea161c18d81db06b20d543c186f987ee1be23c1c16102b60134049435986b234bc6b7435986360c240ed8311052a02645918b59010a05740b08ca302be33fc68781e102720d640dd8ae31ac60744443861283c3006418b830904a22d646db8b0d03c11be618d830903b6006418b825116b2343c6b18d6703a2090456d457d800e1e0a2b9c007086a0d4a042c789010a35ac9398323078e161c2be83e100962d745ba9367000e49642248d3119ae206422886f91b0235d46bc859b0c0215cca4247898f12011467f4789808249cc0278b7526ce2d146978b0a810b35ac59f8ae516ee021421e844925b235f2042cb3f15ca010c191831706220c6c1848d7700061fac0428d3108a210aa042c32300862d6437e872708f212146b7836706d20dac1f181d526b21e2402c8084967f2b945bb8b59062e0c4418d83091a1e01346978b3f008a2e9c6b784ed174635da5d6c1b320b23842572cae519fd2eae02383230e121e349a64ba3890a1f9a5bbc31106120a5c5d18d6701322c8c0b0815d16ee33fc6b580750646499a5d1c31106120a5c6b38b771ad6013c188831b038235f41e581b717bd2dde1488d8896eb004c6cc4b5d801a00249b34b598032353a5a9c2211c712c860be932102e52c5e0ba92ad06b92c3e1928bbb02e12b8e0b08d9119be369c0e78ae295d72bac6148dae95d32e8c574801f16412bf63728dd095d705f40c08d9695c7027c0d98aea95b705840ad8b7495af2d3c58b80d316a5006600c8d668e030c441848505298500663808019161e35ba0f0cd1f1b5615d40b0815b0b0e0c6c18481e107ee075c5ba4853843e49ea3cbc21f16b91c161928b588e030064065815b06220c240af80fb04721c043cb870529851e0e1a284448e0b0c9459187088e0308546ae821f1a61192e04292cf02e1006600c8d74885f11e46ff4199889e214a00cc1990e0a0064007802506b34ffc67840198e0a06640ad815f01f633c407e864d047211e43258019064a15f41ac8b231ba10d663f3870909da1e5c3c180988333006438283550b0615d40ad857d02be12d457e8101047237a40128471085e0f8c6ba80d70e02382c6eb848306a2))) (q (ReplayFast.packedGroup 6 0x416a3d9d02d043e445a0e6c1cd0b2e14ac2c8810b0a6218bc3bc81cd0a5e14942cb852b001e11142c8800906a6042c298862f13fa1ecc54d8ceb28a51ece8fd920908a641aa0e6c10b0012164400681cd18522fa462c8b7d13fa1ecc10181bf037a376418682b90322335c29089f700e2322c01988dd13ea0344195906a8f67042c62c8b7d13fa003c2cb859117d218bc50481cd131a06cc66e83210f6648b47ad908508a2376490447b393fa00242c8860b140e1ecc1a88a9b08aa114c8fd4cdd80121644006835300ee3d047ad84551ded335e5008a090b2e16544f886ab0d12452a645c27f0012003403b8071040631d6017819098b31de45f4810b0b2e16440068595260a18ba62acc55043e089c8f24c55a106088482e480f89a2203a621c0d30221203e134880f0c1a4d02614c10b12222fa40068595260a165c2c8862f0ef107360068595039a3096291852d078530761638bf7840e06f254dd06b19d641f23bcc779043e31523bcd05f0442421239ed0650442421a278c595001a148c1e141cd801a165498281cc8427002400682b9037e509403841cd8216073410984f113fa088482f44f18426417c10981cd0216165c2c8862f09e215dc2848221141224444b286eb056a182c0bc817b02fa281c39e89ef167a4e8c32389ff141a130c0aa810b0aee142409280ed0eb22374180881705c224ea39ec17b02f2055415a86eb047a30aa109c1cd0216165c2c8862f0aee089c504891113fa182c068845308aa281c46e86f70b921bc414180790cfa2ab48fd41cd89e2042c39e81cd12ca242406a8974839b042c0bc817b0ef2073450480d5154507360aa810b0a121bac15a86bd10e633540e68a9b043e08f414682129537165c2c8862f23d124fe0fd81da8ef3042c2cb85910c5e244410f91e88e7b042c2cb85910c5e4212278c10b20a21de41138a09122213c4304810b0aee27f430580d1140e237437886f70506172433e8079155a4132278c10b1412165c2ca85270a3e280449f873d037e013c278493f8012003403b898d03663cb23bcd0510ef2087c8d04779821614245048911056a1af44388759024e013c0d981bf13191cf635589f10d12442a278c0a50b2e002400685950a4e147c35182e9052a0ae403b8f2c8973165c2c8862f20a5042e2cb85910b2a2df45f4806b0c4e09f46128c590ef2042c15fc04f036e3072085c00f1886309429080a50ef2165c1908be916fa164403586270aee15b4284810b12562a8c5268ab90562049c59482bf0ea213c4213868b0eba2ac4569864509721b8467c80dd059a04ec4ab410b984a14840528b7d0e7a042c51c8a9b0d120afa39ecc43184a029448a83db18e10afe605877882171de41598c250a42165c5f48b7d0b2201ac313827d0ada142463a810b045a0c0c15f86890d0e253c55e82d30dc2049c32286470ea22aa450f875d0a86039409d42bf8b2e2fa45be859100d6189c13e8c75021608b418187790566309429080a50ada1424520893f0d0a14f452881270dc21d4431986450c8e1fd451e8a11084e03942618490821731d43bc8c25014a165c5f48b7d0b2201ac313827d0ada14245c3822d0606052c06e82bf07b60acc0078009001a1cf43aa810b0e92006c0c88c29294225a406884cf04d6043239ec00f001200340948c2901a25282085c00f001200343aa87491852528406884cf02150afe2b68c430b2e2fa45be859100d6189c13e822d0606053415f8577023e1cf42cb8be916fa1644035862704fa08b41818c75184a14840528c2914821a145fb8a5098eb1de4159806b0c12142463a473d8012003439e4779984a14842cb800f0642310c035860917d20afc5be8509136e242c4d589a3056a322c3bc80a513261a2463a4c8b97d230942cb8b7d0b2201ac313827d0b2a3166a388d3a8ef3086c3bc80a513251de64d5890b110a1a240cb911b221644fc4338871051a109c022875d0eb2269c3bc88372136034446a80f3126614f409d4c2598862fa415f8b7d0af214cc62c8c25133626dc48589931916015c44f8cd70b9a26bc66cc20d0bf1335e27e8cd1a22a328e148914a99170afc5f48c25136e310c48582b518b2264c004800d00ee01ac304850918e21a0c63ac19710e21d640934c719e2e30a61488f06984b316415f8be900120034621807716fa14cc638892b14f6293402d8c1d09fa30a46124c7198e2310c004800d057e01dc2bc8c1d0b9e29d45c385f898e3174c6218009001a0afc03b8c1c98b30adc5f48b7d0b2e1644a2e806a9887165c5f48b7d0b2201ac313827d277d30ae1808759024930a60da82911e3130960da8f28983b2fcc87a4c0ba29606d487d4bfb949a29243058a3897ef15b43714be98a4614b45f44bf592420cac48d4bf3836606d47884bf1806a06425f4c00d0b2a0f0a5efc9a300b629ba5ddc05500ae266a15fc06b057e14b42988bba857f0afc5be85970b2251725ddcb85037d2e8e29c83fb0a192e16004800d00e24cbc03b4b7d8b2a00349824b779256174c48d4b7385ce4f325a3d01720a609048304af98b2e00242c885770ade34b44d18b4709b6136426e849d093626cc4cb88d504ae2bec4c88af9061600e41048193060a09e40a7898d0c5a24cc30780d301be405a5a3c591001234b46e68597001e269c1b384e50722139c4d9819511aa) (q (ReplayFast.packedGroup 6 0x2644031891296af2624031890e855b05b416b9336830f013c00480370036286c4fe897511de29bc4ea815703d205b416b82ad1242018c4d181630556363c0c342ad855a033c28d81291a724b345ca48558cea0a0c0048281007a00dc20f86770b2209dc13e866b09f60d4c1d18595062a348c5d944fb801e0024085803d006e107c0b28cff0036182412d830d062a13ec5d981bb190e2154194838b1ac6357407f8b571532286c4fe89a311de248407180cf02c640225abc00f01fe35ac5ab89131216244449181631916038c8044d6b91ba23544788c8b02c6410c6f3903a90ab16540d083a289f7042c004803d006e107c0b2860904b6013c033806501624c0c42a84fa9acf0a9c15882ad177d2156007800919fe00f400d83290716358c6ae80ff10aa275450d89fd11de2a64490816d019e359a42ac00f01fe215448789131222248c467816d1916359e071900a90ab145c5ab88dd11aa322c0b188549ac725d44698b57121135762ab80fb0975353e14685490522351e09d94010da9351637781f70f4d34f62a18549156534ee30782690cc134ce17193e09a2f165c0078d169a63042c1b3849d0f0534be5c394b103b5349613a82ef04a5348624c814a9a3f28741ab8a129a2f137c26c84429a1f003c07e93e3020533fe2cb800f19e3110c2a5844499db42a4004800d035a06cc0398f0099d7165c00784a106d215342234b0f82fa2c3a674c1b32565338600d801f003a27d44b285bf03291cbe203851901561aec99f872e99bf06540858009001a00bc13f811303260594101840f00e5337600d817d19af06544b24c8b81aa034c4674c29801200342ca83d5078210540384c25985226325fecacd1546183c5044be98b2e1644035827b285913ee20b84fb07452df62c88417083217025bbc1950b22139c13f9476912340cc81b8e45207a0ddc0c0896c8f73003c07f8aa1153223bc50d80e3291d160e4bd897f0b4a25b2299c009007223ec47388d30b563a3c01088968a5f080c0c844fb8216105c0b2859507de160c184836889732a341ab8a6288cb52bc0a6410b801a1654982810a87bf45948c98223207d0c8652885e31389073667c82f50956052a085cbe907be073408585970b2218bc23284b9208214bc1908c2909f613c46ec81be89f70f7c085800f08ca165c2c8862f039a12e4820852f01aa111427d80a510062452190c4b90216165c2c8862f039a464c1ef810b001e11942cb85910c5e073425c90410a5e03540db8b771e4a0c846ec84f08a5f07342cb810b0b2218bc25c8aa30a5e464c0db85d316fa3c92297c10b0b2e164431781cd0972464c4d1852f0bda0f7c085800908ca165c2c8862f039a12e48208921019e23bc44891590aee00340df8bf715ce37641868fb322e6047c3dc80b117f914be08585970b2218bc0e684b915462a7429789a30a6617340df8b7d87b629ba299c1cd0b2e042c2c8862f0972464a297c5cf232512e623284b90a5e0f6c299452f8216073429785970b2218bc25c8dd909e22df451c84fd10052df6004800d09721194290821300ed14be1ef81cd0b2e003c22284fb014a200c5268611147112e6232852f09720f7c0e681bf134621c40db822322c914be1ef81cd0c2224ac06a81bf10e226da25cc3df039a3bb41118f1888cb165400685250a5e0f0a1efcbe9039a042c2cb800f00121644232862f13fa0f7c297852506a6111427843df821611944fe85970b2218bc0e68009097202941ef92f309f613c21efc4650216003c4fe85970b2218bc0e684450a6613c41ef81bf131a0afe15f8f0290e340fc0db8eec8973042c004846513fa165c2c8862f039a27c425c92f309e213ec401d4b521f513c66d8916d2312115481d44b9821627c450481cd0b2e165450086ab0d1243ea232c1cd0216165c2ca851f08ca27c466e86ab052243ea232c10b1412042c29589110a4e27dc0e68009001a084c4c680770ba6016c79141cd801a165498281cd0972042c0da898d037e11941ed89f688cb16440e684b902162fa40da898d037e37644fe85970c5e013c50484650af215dc28485cd1406081c97a81bd0b460a8416282b9122227c414881270eaa1d643e78871032e182c50388030b7225944fa832b0996100c1c1817d21fd12e6232821f0442073408585770ada165c0078591036a13c4190852d0a4e12e4317907f064e0d6477c87b3808a4ff2278c00d0b2a4c142788cd708ca088408585970b2218bc3d944f1839a06d4232821f0442042c2cb80090b22378c2788b7d06a618bc77c83cb20d911960068595191630942324c8b839a042c64581b5131a0f6c0df4c8b839a042c6458cd7037e06d44c64c8b821627dc0e68597001216440068a090b9a174c501898d040e06fc0de830d058a0ae4488807119ba147c979862f13fa337c82b9061191613e4358844f23c5337e085898d037e22242bb80d111ba047c058803113ea0cac8cc8ae71f9533764f88a090b2e165450086ab0d12446a66bc009001a14c403b8071058e5092614c9a301aa242a232cc29021615e42b685970b2200342ca8465044e1eca232c62f062e11949d74c298216165c2c88b7d0c5e073483081b518521ac4308873d134606fc645c5770ada00342ca835918b313f41e14c298216165c2c8862f20c2003c55189b7037e376482b844f1eee) (ReplayFast.packedGroup 6 0x36246c74c7985020a0c11288d304fa23740b181ad1ade225c004800d061a186c477941718f1358e6be8d8099f740cc0c0903c98f3042c09888cf191601547764c0585060a04469827d11ba042c004800d061a0c541e38c790c3623bc60281bd11aa01cc0b1813119163bb263cc897061a0c5447f83ad0fcb06f446a43ad878e002400681ad02c601642e980731e4508966b781870cd619d433b828104fa09dc12d830d062a08943f2896712ca25cc44e84011ac606ec4af82ab03e20eb44b8805918f2186c4c185d31e5a3cdc1218f5c98f3259408589750262133c0698513121233ec43543ad8216105c0b283ad07560cdc1b489750612155c2aa84cf12f224c44c2850b18f1358e14087e512e635bc13e896504ee259c11281870cea19dc085830d062a0c146d48971082e05941d583690bf606f46b1855712f6257c98189310dde07cc1558dab12c536a6004800d061a0c541e38dc28fcb1f941128d6f030e19d433b8009001a09f413b830d062a0c1400e88ab114e36a46d88dc3837a01ca6d8c8b51156042c1868315060a105c0b283ab06d217ec0de8d630aae230444f930311361bbc0fb82ab114636ae04192549b53229c0dd889f02c62e74108829511591f961128d6f04510c6650f8a0104222902114c1870cd619d433b828104fa09dc12d830d0452186c18c896712ca25d46be80d31c910c666c083191afa1f9450d80d31ca205fc72243199b02042c4f788a713f636ac4fe840103ea3a8c72384cf048a034408789110e9604c438a92dc8453165c2c8800d0b2a18bc18c84670452364620b83c08633042c0068595063211ba6bec7e5048636c474947e59d0a087c72342259ade061c335867500121644140827d04ee0d946c883511afa11243f28a1312da366c6d48af7044a05fc74347e58fca008c6dbc01f11391f961b28da9044a3abc75393331d5108966d582251b62087c4b3817f1ca108967228e8b1d263a3c7468243090608943f24dab93de259457b824302fe3a4a6d4c3651d463a6c9998e9c9b230d946b781870cd619d4140827d04ee36a46c88dab12ce227400f8be115ee36dc10f8db11c8d36de75283711d4d36c610f82431cad36464f789651b36365c5f08daf1b223a7a6d7c17f1d320dc474d4dab9b36365c5f0821f28aa39425f0ce8b17c23a226d4c1870cea0a0413e8277142625b44fa8d9b1b4e28b41088d819b023a1a6d3c30d060a0a526cdc01d004622c26ccc5550d45365e6c78c811b0136461218ed4990332041ba8377238d363e743915f06ea458a6c4ce9304863a126c0ce9702fe3aaa6bfd4291d0d35f60048591273935ee4b18163131135be33b810b001a165435e841b02ca35bc6bcc551078935de1208243203135d64b38023142535be0c386bd08360c1418a80c7001a0f426b5c54f15d5358e0858165001a13ea6a5c54b078935265bf8d3900463a6c7538e4d1d1603ac75e4d3992ce038c4bb4ceb933e0d5c4d34891942625b452d8a5901c608ac0698a7311212cbe25d8bd916fe2cba5eccbd9143a037c4a64bd981c2038c49e4b7fa18a43441bb8e62965f12ec5bf896d14b608ac850817d1cc529ce0be8e4094db24644918357123d222606980cf12411af62ca800d078113ee2ab83d183b6026a0c3c66b0cea19dc304810b001e0024140827d04ee0a0c12d830d062a006c01b803d083e059429a81870c3613ec44483a306520cdc2338d5d01fe33ac5ec83d1156223fc4c180e3099208ac087816d0e8a279c3ae9303011201ec4ab82d9027d0f46004803d006e0c3418a82af14e629b447488eb0a320fec6028b2f0d7a0f443ec886e965f17342e985fb037a2cba602c10b009e06ec09888d500b6233a539c10b061a0c545428a710a320fec53986bd10de1f641e8804f037604c44d3805b124529ce18683150b9a174c2fd81bd180929b60ab801b04b60c3418a80e3099208ac087874914da1464287851d12e229cc48d816d1a962734058930294db1bac40285fb1a7229b41ff8a749a730fec2028a8897b3238450a8a27143a285c0ab851907f61bac15784c90f5e4cfc35e85cd0ba617ec0de8bd899d700342ca8dbc972b023498148898216002401e8037083e0594675882908dd13ee0858009007a00dc20f81650036096c4f788dd12ca282427d83a310aa26fc444836913fe15643cf8a0c911326fc2a9855513f6178c5064855862a1e6e18281da89f71bac46e815713de14d400d800f066e0e2c23389f71aba146407f89ff01c613240878749045620140b683fb080a26fc4fd8bf9140508ae85790b7090642c2114c10b02ca0e8c675846e830f19dc085828300120a0401e8037083e059433586750c12164413e827704b60c3418a8cff09f60d4c42a80b12606061c3cd8229045627bc4df888912ca24440b68063233226340ce926c8457002401b801b172a23841158966972b2e5464380d320de090c82b4c8791a605b446c4b95a2a2412410f91988f3700240068121255108a6304810b04520ab698389108453002401b801b055a259c46989631212055c26780d305ae018c088895f0e8e4d2415581e70f360c041148d3904863522156c22b11c2233c46c816d00c623540b1903308a24552115c157099e034c088874726921e6c11582ab16ae2e540b69047043a40ca115c22b02c62d5c0f482ad172b)))) (q (q (ReplayFast.packedGroup 6 0x225a6e1c0231b36272421085e114bd36c6475802314ad223e3f2800d083e107404b8db703aa36c47d28fc5111e49da6dbc8d9003a228a6d8c1d50bc23e947e2889324ed36a6140800d0b2a36442c8800d0b2a17146b1c419078134e64708d75003a107c4554b07990e05b4011801d1392107c451467783a2270a124ce971d420884742422585020c541828b07044a25cc124857103b61b944b185e3130909261408225160e060c33b867b04920a0c469827d12ca09dc4b3810b001e00342ca81651b5216e46b180ff12ee34e40c3863b06de26126b1c97b12e615546b14da98012363e01e8b58844b19dc583827d050225940c1859104ee0a0c6c782248cef092413e828112ca060c00482770506136c272803d0ced363e2bf84110826171433d4b07849209f414089650506060c00482770ce22c1c11284151b1d2c1e338827d0502259413b89670306042c0048283061a0c146d48db1007a107c0b28db70dae153c364829712f2260c58389689b6f19c40858da9050600241408db1007a107c0b282770b2e00342ca8d4b0cad36c6124827d050225946d5c18316b136a6140824904fa25940c180090506363e01b8b5899bb2274004803712e6234c4b3800f001a03ec498809501be01fc714467791a6003c07f8d390cd7396c72f82211cd10926140828311a6055c13e896504ee259c12d830d060a19dc602866b0c6619bc66e841f083a22744bd81f90dde36243228d39052a25a410882cf054609226c4c97b12e6358e2ee898499bb234c6028967001216441b2896d003e227420d834f1902084414a89688cd70a0414188d30cee301433581830b2219ec66e85c512da10846db4cdd801a16546c846778cd609f414089650506234c13b89670306042c2cb800f02ca089433b8cdd06d203fc4bb8d39030e18ec4c2854f088e08ac1218d49a176120c85e4cdd8cd6060c33b867b05020a0c13b827d12ca08944b9810b02ca234c18a83050aae15544c28cdd12da16e42ee897a99bb006c2c8800d06d6007c2e2889d07a20ea233bc28304ee0a040c1827d12ca19ac112810b02ca006c469800d062a0c143378677095a155c1d5896d003e22741e880c68cef042c0b28597001a165432b836f8a9e0f12112c10b02ca165c0cd836f044919ae00d82810506234c00780090b2209dc26d84e509c219e407f8d3912da0d9c1a88d4906e60dd4864422591a6259c085800f02ca066c2ad8553130a03ec5ec8977038b18ec0c3d0c32152088487341838216165c0078595050209dc141830d060a19dc3358183044a1b3c0e2896711a6061c60281650a9a156c2a98979088e03ec4988bd912ee18ec86190df1a9e109c4b48975052e186c3514c05882a104433ac89d0acf007c4b6418785020a0c0e282250306061c3358677021609dc33a8165082a159a33ac8d312ce003c2ad855301f62f644bb863b1cd5159e0e282810306061c18683150826103c0de822992e225ec44e8009001a01cc4af80590ba238920e2c2250306061c33586750cee0a0413e82770506096c18683150ace30141fc84150822104c1148d9b1ac6366c6c088ab142628840fa84d30b523a3c0b1821f132207149ab4c93843e3a3a629c24504823a8a602c10b001e05942ad855301f6301447088d111e2039452e4c05821605942a9855b17b229745ce801d1aea22ac1d583f5018d2e765ce8e6694bb297457b8b9d9cb605fc72e4a5d8fca23a484e8a01830a42ca474c17d1739159e085800f13de23742b381650ab6154c07d8b1d13fe18ec85b90a919ba39aa2b3c4150822104c6cd89f50ace280a112c183030e19ac33a8677050209dc1418305044a23a40858597001e05940cd854d0ab6154c4818a2901f6111c5ec8ab314020eac1158a69004636041218e6a9403156c4ad8315060a0fd40ed80c713d6232c0b6807d003a38ba474c30504ee0a0433a866b030e060c1128571082a104420982291b361b945348ac91452159e2d48af68453060c207841505063014474422598a626120c1c66b0cee042c2cb8591050209f418282250a6a05940c189730a8a14fc29c898512ee25e437086970c5e10c425a936508dd060e33b810b044a14d40b285670aca157c33586090b2e164413e827704b60c140c189ef13f6151429f8539141a27fc50086e119261a5c34189f10c5e282416782a908621ae425a887306ca335420f81f5114d060e182825b050609dc13e82810c1219d43358187044a060c33b810b0a6a059452e8d890a8a08a26c4cd63142d08a633a818704ee0a0433582250cee042c29a8165060a096c141827d0c12060c52e8d89083e08a26c4c2250a7214fc13b82810cea19ac33b810b0a6a0594182825b050609f43048187030629741b28d630b2e164450f8a29143a1b8425a86971afb10c43174a5d804600743f28c790a8a14e46be841f1aea29a452e8211192628b26bec8ab119622f41088c93115931e652b841f11692e760c08243231d1f965ce817d030a467a0c1c5670aca157c29a800f0012003447088dd11a623ac2a28539120623cc3708c930d2e1a0ca5088ff04220b3c1518d810d722e74439818319a90896141830d062a089463c87e49adf00844734c79850608946b78897180a23a414088d304fa237413b88e1030e19ac33a86770b2e16440b18c790c5e4b541b288e70042) (q (ReplayFast.packedGroup 6 0x32445e947b18dda01ec5df82d302a60a8403e840b176a1ebc966812701421ec41368b91173d35b620187af259a049c0278057018a2bb25f9cb2d01aa2f0c3af875d259a049c02780c9006237cc5e084030656132c6b687ac965b2cb459580d1178d2cb606a80cf16590afe5f982be9baf01f40f580ac9b9b037c130810e9a77133469d4da982a6100403f8da89b63047c0b282750aa6040a6d4c5471629366e2a192629a830a0c274811c906735043e788329b1f03c46bac55d029535be2938d5d882e059269cc52719fa0cdc20b8165094250820aec41b02b933fe27482830cf9321e31d86d498a7055c26a87169887191498b4bef8c8a15543724af5881a2bd25cacb9522fa06dc78e4b95836a06cc7a44b1d84ce310a474c4cb08920dac00d8329002a0dec1a88025268522465cc888e8f3f034c3cf488f81c2043a3cfc40b04ce50da337c3c70ba60cac1a68f408cd71814251844689f707547df428188be059213bd2ab15c63612124c1851bde48f2073c2470916039a112c415296d07166fa84a907e20fbc22093050fcd062e99393ca83070a0413e82770506003c2cb8183044a062c27d85710ade15342ad85590aa636dc22386570cf609240e288e11aea16e433541c58b2e195c0e28bd911a2039447841c58cde1e7c00e88dd12060714478479f919622ec0e288a68cdf006c0858315172a031c3c1866f02fa05b485489eb0c762762337c22b213a42b485a822113fd19ae4708a29144200744558b950bbe270a124c4fb0ade060c13b818b0ab2165c2a986570cf6003c2a68447050636dc2ad822500120a0413e8249006e00f41ce8b950b7219ac51489c30bbe2882335c5970cae1e7c0b68891137e27ac4ec8bd903890926335883904922c7472e466b91c227bc5ec866a89f7062c085828104ee0a0c27d88e10cf235d4337467989ca19c620881648cdf09f413b84fb13de0a0c0c180090502363a27dc18b044a060c0858591050209f414184fb02ca10542088413160e17142c38b59140619bc2d489f48cdf3a7c42a816d137d161e6cd8d6f112d13ee11281830b2e003c0048591050209dc141867109b61394270867901fe00f41a8844314ba0dbc3f288e9020e0f46122905486df314c6c0418b844a042c00782770506223c1e8818b0b0e0dbc6c084fb02ca19c426d8c5301fe2e7227dc3d1031608941b78d810b0e223c0c1827d04ee0a0c2b78db71b622e741b2824104923a6c46e93f501be155c49d436f8b0e062c44782250306042c004828104fa09dc1418315007a1394a40816525ea0c3418a830509f6076c1b789fb1b52280a1b7c1db06de35740b681d51f7208847e2436f86de453c7d282110357011c0ea81ab110e49021b7c00d0b2a05b45f789df0bba0dbc4f5458784ee285c0c5888f062a0c142c38cfe89f70c5418281db0b2e003427d809b0aba195a2c3c31525e9062e1e8888f0306042c004828104fa09dc14186790cde05946db8587031616e401e883916b227ba41ccc87272e39aa0c5c27704fa0a040c1822507a2161c2d1825b061a0c54182818a8f0307dc0f789ae8317042c0ed8bef1a7205b44ef81f707fe37340c58781107217c436681bd259537360b689bf1abb06f46bd4d39944217844e1458787a2060c004828104fa09dc1418315060a161c4f78a17049200f42dc8cff944217840ed89c28b0f161c447810b0cf2059433783d1044a060c0078009050209dc1418315060a34e401e839d072637346ae847719fd374e4e88a890bbe2a526e6c1db021605942cb800f1b9a153c7ba879e9b9f003c004800d29451e7e085879e9b9b00342ca83c48f3f11b482688ef154a27543cf8a989b6f003c07d855701fd34e600780c71d2e314c72e814301f5161e447810b0cf2059433783d1044a060c004800d050209f413b8283006e161c74b824913de34e4629930328c639722c3c88f021619e40b2800d0b2a161c6bc8094990f314c1238eae8b0f089413b93030b0e09dc112930317de0a0c1408009006e0f440c1827d190e27bc4e180811c7638b41108e30990f2d6469c4bef942e05b44e84891990e23821e8c88f044a060c0858283003622440b283d117de23ac44b802111ce36c42dc88f71b6e37260068315060a370e0ed80969b6f4c0c2f08db697df223c085889102ca0f445f7801b044a060c13b8283003a366c45a8db10cde16e44608dc30aaa17744654dc3803a22ac2cb800f001a0da407f88bb01c6061c31d88cb0a9e1574223809504564c0c0b68db69b6319ec1d584ad06d122465f7801b044a060c2cb800f001216441408277050619c426d84e509c219e41b480ff06a2110c4748023112123a63f288e111de23a48264ce185460abc52643d1862a223c00d80c7001a0c141e8800d0b2a35e25f7c01b111e08940c1810b04fa0a0c18a88dd19c2008c45389f5018e13940b28bef1b6216e45014db193f60c5418281db1b5317844df44fb801a0c5418284fa97df139433d8bef0755223e112827d050636a444788dd19c2008c453841f13e936a600685951b5236ae20d83c09b530a0c13e8281160e36ac13b89ef044a0c5418281db1a73229c4fd800d137e025c0b680811c5d2c1e0048037083e00f2447c28304ee0a041128d3903060c5418281db160e36a43f28211111e36c46e188d911ce178401088f70842) (ReplayFast.packedGroup 6 0x9bc054807b014e4ce4088804f00ae1d2c5e1871515ea2f3497a839907c102a609287550e9204343eb80dd029e2dc2053c2c3058e139c59584e5179e09bc37684d917920b245a78e030982055415e8bbf05420c3c03d8129014e02a409287550eb24b343a483010f5e1f5c168853f16e22ed40488bc48253139c595801d173e380c09487570e2a04b45e680ed8b7a17ea030c2c9058e0b0c5a78155057a2efc150830f10822cac03084c109ca13647018bcf17921bb413780ed00360324063804f02521d543ac875b0e921f5c5b8808901162ed45e282d115de14fc1808bcd0ad607a41fd8b9f178616f49e140ed84de03b2030c2c3058e2104595840705922d3c15e82a1061e05940308bb3019201ec00d8033173e09ac1d2814716590e965a780ed024a13243a88bc90eba37ba0a3c2c705860c3c03080c900662e7c5d9840702ca2104595830d028e0e9423b833717062f0c3408bcf0dda1354212853505920b1c1618b4f02aa0c3c36292f50d0614045e68bcb080a4b1a1d2c2c304d6101c0b2853505920b1c5a78155061e182430d8467179e0f8437684d517860e942d1866510b21c5c2028c24874b0e8c1fa8fcc828f09ac20381650a6a0b1c161830f08de4bec19b8b830c12186c5e192f5179e2f3437685a709aa1014629930c80c3101c0b282c3058e2104595804f00c2006c01980b1173e09ac16382c305420b245a78843178e0c0c09387510eaa1d743fd8749074a2dc42ab814717920374264810e874b14d416382bd05862efc169813b01c2382c5e44061880e0b0c163884105920af418682a1061e031c67e804900f605944c68b4f00224a2403083a515c22f0c2508def08de1d7c9668dfe99fb101c0b2804900f6013c29a82c3058e2cac1648b4f057a2efc150800700ee33f45e38b2d099e04a43a887550eba1fc46f78bc915c20ca422e84590c12109c3628bcb0d2e15445e98b7105aa04f2570cae1074937be29a8bbf0aae2dc469cc2d3027933f669c8ae119f9210618684e71bdd101e16482c705862d3c15e830d05420c3c181856d0aee14b436185290a462f0c6ff87550eae1d2438a84071bde2d3c5e38b2b10820324063804900ee005c1d283f1077d210600d803310822e7a203cb4f1786101c5df8bcb00ea2bb402b8efd0d1638363718bd2880f2cb408f8c4b003600c45cf8aed00ae101c0fa80ae9bff049c0928057165a2bb46f7c031023d1ec642282c7058602846ec8bc5057a2efc16982c9169e0554150875f0eca4b3443f8127024a37bc6ff8bc11c060594296852917862f1c02b87b115d9380e26f84e7165937fe42282c705860b245a7871901421bb40aa830f09a223a62b584091849211616382c3014237645e282c9169e146c2888bc3075e2f2a050c2c705860b245a783030ae2028428d851117862f2c20c840f179a2f142ee8bd30d5f1a5c37140a187f20b1c15e82c305922d3c3768155061a1abc6ff80a10eba1eb426884c709aa2f045e48b2b082e04bc4748bc281430fe42bc8bbf05a61bb40aa813d01424b343d784d1098e2f045e48233083e2f1403f8aec81432efc169813d02760fe46ff84490dda263c1508127024a010c08b8709165621142b084d50212314c050885915da108420f8bcd1782169430b86649bff1bb40aa82a1178e13343d7856b259a1c6409281171659376616382bd05862efc16982c9169e1bb40aa82a1061e37645e48e031bfe1d44966875d0ff604f403d807f15da031c00d8e0b178e133407787af16560ff40188bc09c170b1c15e82c3177e2b8c5868bcb0aaa38265e9868b09ed380e16182c71bb22f241648b4f0a2e380c26b8bc69bff0b0c1638dd917920af45df82d305922d3c3768155061a0a840928dff178e2cb4266812f022e03743d88da915d937fe16182c71bb22f2458685551bfd376616382bd05862efc16982c9169e1bb40aa830d05420c3c2638e090ebe1d7438c92cd1c16049c6ed87ad009e2f0420083ff07f62bb45e68bc30192376429687669c170c3c18682c3058e0b245a782bd177e0b4c70487610fee131c18185170a222f1c5e58e030ade138c26f8b2b178203841ab84930c6618d45e986970dc1380e16382c305922d3c2888bcb0a12380c0b24e09898e1bb40aa813d027601ec03f80dd01c22bb459580c7005e006c0188b9f178216ac1fe8357070218c44038517277a2f1a701c2c70586153c6ffcbd3058e0b0c1878de49bdf14d42ac854d0aa62f4c5e58bc90d1637a631a86d49bcb1774612c5f917992fce30d867c91d3037416382bd05862efc169813b0ebe4b3438c875d0afe0fe42bc82c9169e0554150851b024e015c5768421083e10545e68bc1178a1bbc6ed87ad179213442698bcf1656186c67f84ab08e11ec6150875f259a049c02787610f9e1c643ae82c7058603542248b2d05923094186830f0f62047c0188bc1099637942b586ef179a1084a3e8bf30a5a23a41f04de5858e0b0c18783f9080610245e18bcd1bb314b49e1807907c11ec62bf84e909ce13740648bcf17822f2401786ed173e376c1368bc50f4e32540f48bb4822f2efc1698153061a0a84187813b027a037403d811b022e1bc4097857f0982139c5e78bc917821bb40728bbd0f622bb401780c5173e013c13685ab024e1d543ac875b25d60c046ed866303d22f143198635176a))) (q (ReplayFast.packedGroup 6 0x2d3c0aa82bd177e0b541d285a50bba2f042088bc481471bbc02885790c361b1418680510afe2fcc319861b0d020fe42bc82c9058e0b0c5a78155131a0af45df86830d2e1a7434d92d717a64c3c2da82d508da2f042128431179213142a086d510f621fc3fb8717091a146c1ab8bc3081e2f12028c2c3058e0b245a7830f00a2142428b8511178e2f2c0518bd3014e2f3c27081650a9a37945e240a7858e0af416180a317a60b245a780510a222f2c28b8bc715c615a42af850905420c3c181884516e215440b284df09c62cac6128bc1179218d45df82d50b4a179c0fc81ed15da2ed404481de81470b1c16182c9169e01442888bcb0606153c3574051858e0b0c18180a3028e2f4c05382c70586051c5e98051178204a45e6840901460b245a782bd05420c3c18185770152136c2748bc91656217c34b86e10cd21b12054c2c705860bfc5e384c1028e2f4c0288bc102522f3420480a301520b245a7815506062f3c2d2847d0ad61eb43ad87fb080e2f2437182c705861a0c34b949d1795101e16482c705862d3c15e8bbf05420c0c26e8b2b165a20dc2038697179511f616382c3028e2f4c05183030dc61b9434b8bcb0a6e14f45e48b71093e052a203c6e10c6611f2180c6af17950bfe16382c3028e2f4c05183030d5e0bfa0a3c2c7058604a45e680a300a22f040a38165080e13845e785a50601101e051814702ca0b1c1618051178204a45e6840901520b245a782a10a022f3c2d284068a0313040aa84db09d22f24596854109ef15ac3ad8124828f028c05482c7058601445e082c9169e0af45df82a1061e14b4294852317862f1c5e584cb028d11fe3368164880f0b1c16180511782134405180a905922d3c15e8bbf05420c3c20381650a5a148c5e181471795101e16382c306020af45df82d500a22f042688129179a102405180a905922d3c0aa82a1061e15dc1d28bc909ba2cac59684070a922dc43ca8bbd0c6e11f659a8851259a0492203c26f02aa20142b0886b0e9207e4027811115da006c06443a58a8218d438b887f10b21b5432e86830c121b12180c2c7058601445e08129179a10240518529161a05945e484e30a8218d49218b2a85ff0b1c1618051178204a45e6840901460b245a782bd05420c3c5868bc909c6217c595412f81e604ba0a3c40302aa1a2c5d1853b1ada2f142b5807b0eb61c6469c812716e2015c0458aec82530c3c2fc40a985860b1c4c6830f06061bbc37486ed179a2f4c5e780a90252051c33686e10d261a542cc4147861e4bd2094c5b325e902a618180a782ca1b0c37140a3858e0b0c0288bc105922d3c15e8bbf05420c3c0518bc30152029c3778c24815315bc2b682c705860c3426584d1098a134c5e38bcf17922cac30d8bf30d0212c4251811d170611b2053c4030a6a05546b6856b00f61c6469c8b710aa215745e58bd30d161432051c2c3058e0af45df82c9169e14d40288bc102aa0a8418783c701462bb40538b7105a602a4440812911d20b0c163856f0ada2f043748bd3033615545e28bc906ae0d8c6b841298ade14d416382bd05862efc18684cb09a213145e38bcf17922fcc2a585550c662f2c5e9868b0da902a6150830f0eb61c640938d39009e01ec06240a78a6a05542a8855d0ab6155c5e58bd3178a2f2434586e905aa0ff46ed84c50e2e1e8c3ad887f0526049c6438045042a0174391879081470b0c16382bd177e0b245a7853500a22f040aa830d0816028c0538b2b09a602a45b885510aba2f2c5e9868b0dd252a2054c56f0a6a15b416980a900fe2f140cd855317a62f2437480e1284502a609e87630eba1c543d682ff0159029e16482c705862d3c15e8bbf00a22f0418680a3081614d40aa830f01522dc408b80a70ec61ec438a8bcf15ea02b45e681f5253a2e7a054c56f0a6a15442ae8557102e2f2c5e98bc9177a1a2c37482d5098a2ebc64340a7881615bc29a856d02aa01fc08b8bc50eba066c2a98bd317921ba426287ac814715bc030c01b003e047c595405185920b1c1618b4f057a0c34150840700c22bb405380a9024a049c02780571786014400d811f0ece2cb2028c2a105860b1c15e8bbf05922d3c0aa840700c22bb405381650152049c02880a30a6a0c3c0a38bd30aba2dc4169813d0ec61c54094414785420b0c16382bd177e0b245a78155080e018457680a702ca02a4093805100ae2f0c05185350dd2051c2a8854d06122dc45e28bc9169a376420087630eba2f3c3d687150986132457a8bc716562f3430d85b90b91051e15082c3058e0af45df82c9169e0554203806115da029c0b280a9024e0144051853517961a2c27b82c705860c3c4008c6302532bd461240a382ca14d44c780a302522dc42a8855d0aae2f2c5e98bc905aa1a2c27b88010fa61e8c43f8293190e49ea094c1650a6a0b4c03f8bc50466066c2a68bc917a62f2c374868b09ee20043fd87d30e321eb443f813b08fe1b52054cbbf02ca14d43a888750eba1fec054812916e20b4c03f813b178a08cc0cd854d17922f4c5e5868b0daa121c27a41298a6a15442ae8e09179502a63a887fb0eba21d43ad8bbf169e14d40aa8def179234e45b885510aba156c5e58bd3178a1ba416a868b0daa100427a847d0ad5029e16182c700c22bb420382c9169e0a8418783030ade130427284d909ce380c5e78bc91656) (q (ReplayFast.packedGroup 6 0x135c2938553168a0592357c04b0ae91a9e270946e8b4308542d093ac8d3b1814222844309f2125c0b2469b8022164469683508d2b07f498081908d2707449fc465d84e2094c181822e81830824060424d8306093432946438c860dc49da4643a57244b22e4c37302fa319a2c2c7c90f7a0d6c2c283308b7b2c04222415f8b1e057c22345b386d238040cd45698a0a11122b2c44309f208ca2b0cb7909161f1c42691a28a6f0bd46ba452396ba4c1c29286a68a2315046f4450d8a82321a284c7d705a6150c07085018e8a1d7409d44f781e2053a27ac20b04e6058214dc74d00aa0a6a247c5cb18b112362058dd68313169c0c48af088fb09fc0c8445d85b2151c09f44078afe136c1b383f683bf0c0c18781de87a34bfc0fd830303bd0f361c58364874b07fc062438387121aa49918ff30aa60fa418b816507ae0d2a1c0cd7707a2402a197c59f0c024e4a180c2f30dc10bfe10f822321ed051e231814706a64e4c002859307850bf60be82cf8486346a0a3c4630b1a163c197412fa04a4244877912d221e03ac8804129869a0d2c003858f0889049621f84410b1e4e12091c3bd077e1634002835281db1cc438a8749100e0bf408740a982aa1474a028820814f082c07640a38b723422050c39925c1018630d868080a30b1c16182c9061a0c0c5a7815500a20fe42bf8061178e145c05080a315da108420f841508362f345e08bc517861bbc19580a9165a046c08f80a7003600bc4038b9f0c6216a41c140a9858e0b0c02880a315da01845e38421179a1bbc18182a105922d3c050851707f2055427b82c7058601440518aed082a2f142b88303025d028e030805105860b1c1648b4f057a2efc18682a10606028c0548565024a2f0420b8411083a2f0c5e28bcd00ae151429f853903f22f4c5e48bcb0d2e2fbc3898bcf177a098c1678122824b0c0c150830d05920b0c16382bd00a2018405180a9169e2f1c28b83f9025204943aa875725d61f640a38bcd05fe2f142078bc300ae0cac1e642ff80a215c416182c70606151429f85390a8e2f4c5e48bcb16e21a5c5f78c270dc22f3c5de863304c62e6a0a3c2a105920b1c1618b4f00c22f1c28b82bd00a2028c18181250eaa1fc418680a90142104c20c8bc51786151429c832b17a62f2c22e86970c123472094c30305420c3416482c3058e0af40288061014602a42b88b4f00f604a45e2812f8a8a14e41808bd28253103c2098bc3179a015c622877e822f0d5c1f340a9969e02845e385170afe02a408f8b2b022e1bbc6698bcd003e10745e0411787f2055427b40a9969e2f1c28b83f902aa02a45e686ef09ed02a604e8bc7169e107420c8bc11be62f0c03a832b00ae3bca051c09d06060a841868b4f01422f1c28b857f07f20554596811b023e028c5e6841d082610645e08df3178a2f0c03a832b014e015c6838d1281472cb4186857f023e006c08d80dd06060a840508bc70a2e0fe40aa86ef0146015c5e18417081e2f045e280a70f5a201c3ae87f50c62045c5b880f317920d5c1bd8451091d029e29f8547179203cc5b840a383f22f1c28b83f9163d02865e384cb099a130c5e08bcf1792104420e8bef178a04a45e6406180a215fc16382c3061a01845e6841d08322f0405084d109a62f3c595861b17e61ad42e440a185920b1c1618b4f00a201845e684191786146c2108aed00ae0fe4150944b0fb6028419483cc81430a8416182c705922d3c02883f900c22f342108aed08322f0c02b851b0afe10745e0944b08262f142bc815516f611bc30d8bcf0dda15ac6ed8539179210c45e5406180a215fc1fc82c9058e0b0c5a78155061a1bbc0518bcb0a22028420d8417081e2bb45e08bc50a72029c5e484c506ae20143e7806106f60e0419485a516f6186c5e740a7858e0b0c0518bcb00a202842078bc50a72105c5e082c9169e1444377857f0ae20fe42bc81550606029c5e784d10f5a1fec2ee8bd30dc61a0c36080a8814f0b1c16180510142103c5e2830317de04a2050c2c705860b245a780a31796144402883f905420c0c5e180a10a6e14e429e8bc9178a2dc420a841115da2f0402b81f9024e311c3ab807b0e2a3054057801f1655028616382c317860b245a780a317961444377805107f20554150812f179e02845b880a715da015c0a3812725da2f22053c30305860b1c1648b4f00a215c437780a31796029c5e98155083e10545e08bc509a22e8c34186e2828f1bbc0aa8057024e311c966807b0f5e37c426a8b2a825f0b1c16180a717a6028c028857f061a0c0c30d8bf317de1a04321857f0af211c423b84470b3a0e54003834e814f0b1c15e82c3177e0b245a780a317961444028857f0af20c3416a868b0a76029c5e7861b17e618cc36a88790ffa02a627a842508e1029e29d82c7057a0b0c5df868b05aa0b245a785110dde01441fc8155061a02845b880a710fe1c5c62984c7165604bc5e440a78daa18d431b85dd0bbe2f245de8bc5176a024461340a380a215fc2bc82c9058e0b0c5a780a3179e02a4360869717a6051c5e1851b014e2f242188470828f103c2ee8bc481530b1c16180510152103c5e2857106061b8c094c5dd17a502a616382c3014601442b8857905922d3c5e1851b015210c428340a9858e0b0c5e780510ae20c0c5e48e0d014f131c377805107f215e416482c70586) (ReplayFast.packedGroup 6 0xc7e2a2855f063e0eb44a1455f875a253218fc00f0012003426283ad2936251c16a83571ada1b5211ad2ef0306165c32b86330216003c2ca86830d4a1a8c171825101ba03f427482350eae0c7c74d8bc90a8a157c2b18a671562255c54884c506ae35b45e9455f920e248c2a28a6d12322f4c2628d6c8a8b157c2a24563863e042c2ca85970d464bbc007865703061a94171825101fa13a411a87570c661a0c28e8bc910f215162b185410a8a31ec52d4879a5de16542cb86a50d46195c171800f0306094407e84e9046a042c3ab8bc90a3a0ad40aa831f0dd20374319868314aa0b845e9887910fe4cfc3b281970d7604fc3048681052a1c6c187807b0b222e249bd92cb0b8a178c03e8191005e22d252ac94d128e1ad44a1431f821616542cb86a325de003c32b81830d4a0b8c12880fd09d208d43ab836901ba18cc559895b15a62a542a181530dd60a5438d830f05420adc15d89bb141a24b428e86b514d2105c5f8802b130a09940b18a55063e2a9419b846d27e60e8a52ac5cf159216e49e146b5898a0d5c1fe94430f5908d62cb86570b2a1a941718ea104690eb669e82e11a8d08d62c8859525de060c2cb86a50d46195c171871b001e094407e84e90c66042c004800d0d0608d43ac81db00ee1ad474e8dd30a9a059433c83f91c0210541a783ad0cce11b45b18a9b1d2e29bc52a4e9780123aac1ef89fd141224444fa8e9713193aae9658ea50bbe26ba752c5d10ba62b121efc77907bd2a6e5528a7f137624b45068ad301aa174c54d43ad801216441a781930076334c75285df14fe0eb45064ea59d4a2732669c97b14be26bc6698a028d6b165c32b85950d4a0b8c0ed92ef03061a8c007825101fa13a4004802b0d6a064c2fb86f71ba6104420a803a9ba7374c753d4090bc617845644c7b950a251c63d8a948d6b2ab400780fd0306199c35a4c7b898a31ea1d6c98513762b4c1d688ca9d4b258c4df898911460eb44f34ea3914601fc4e84ea1861e0a5274ec00d0b2a4de41e04e9b85760a52726c5190a3624aa537ca6f128a393453f4c05803606546a08587180a234a74bc05b0cdd3a4637786ed15813a2e5db8e8b030a05f48d54e8b97c23aca6dec00d0b2a36f41fb4e8585e60b943524be19b5e2f8267ac55119e930d616b82db186939a62aa93309cc301fc22e4a73a01629cc8044e5b80ce527a72bc2e304a5395601185a91cf535de17a809a99f7161c5ce4c5398a635dc67d4e51924a243c2f0891e9c9b132c63d4e45826611e45ec80e511c13906496890f0bc6247a3d7c159098a1eba71dc5210a9605921d1c4e50745384624382471439172686790c70b9239922f8c4e90de2040c2a8816483e707cc20485f09c1b008c705cc591d6605fc74c4b35966a13549a5810c86c7129c1b146918d224f2a4eec5cb0a0a0ef245fc9dd117e106c1d24e099dba06dc7d84b6196c2088c1108eec9c07001c00583c30b1a0d4a6ffc4a707de19e41b34def8c0a111a6f4c27b277937960fe82eb03b5376ea0392390d25036e02380da908b0e244224dd9812a50ec04b4b33801600142cf8b329afb07549ad9351171935de0be8185209d2d968088b652031328665090172196114486e4ca19942404c22a90c69aeb061462a4d71a14e427c11190089adb21ec3fb84929943114c227900e820305340804c4f8116053a155cca118060aac6274ca185660abc5e347af88161eba5bfc35700fe3faa5b3c35716fd2d96241901296c72d9c5b185150a2e2d925b1cb6716c614746504b678a26146428d8b668e2f056438b4d6b8c3614a42364d13843e089c8604d078efe2d6213ec2c304f933f650689fb0bc626fa66ecd6b02c9334e0b18bb6990f033c06889fc8ceb041433a8cdc98cf082c0c94c639266350c44f4bb798b22f841bb837322f52c760f781e9176d133e2678b1c98b33a248b7818122a1314e72894551c89311670b8e2302fe3862593c4cb09a62c9a141c4e9050619fa612c3711cc130568ac8ea1030a46fa5f7d05b20c2113c82b4b619e4a2d8479c4bed8a5a1b2a30ec69f196d09f613e861d045d2f4e17086d4979b108466c4bcb8782140c33c4bc98a0609525e2c3090a96005c1ee8b1a978715c42bf84b697834e849a992d2908f089c957817f28ae211a5dfc5cb07792ef61e98164976b520433d845f06a12ece2a6855101352e8e1938812973f075c6dd4b7188ce52125adc3e926c92d3e0268574968b1284595c46302c90a6e0f8829a963f012c0088aed0b2a2bbe20a83c095db01c491f807295c3180434f8d7c95b72e1c3ac48e98b1a164c316486b8822107c04a485f8bfa199c329849f09620592426c3eb078121162ce836706ca2d142ce872290870d9ca5f83648afb167c2338601069615f41a84841a5560f64025858d078120de29381649043042c1b38e010de605923fec5fd0cce194a3f8d2e517d9012602493808fb70da49b282768fb301345ad47d7800a0d341d983648fa7001c3d8c4a70f47111c3cec4430a3f0da4700854d0a3e34b40b24791843e477c22891cc8eff41340be84f08ecf0984071810c853f0b9414f475b9b7230bc1fb849b0e03012c3804759856e2b6a3abc54d081e059218fc611063e03543ce47558dbe153c2aa84408ea3139433e438d8b8e0e342e147238aa62c6a361c59d002a30c403c8bb10386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33540f281af02f224cc4988c1d08fa00bc4a881f91135133e0858e0116ea0da21fdc00f001a0024a4d8257127a430c108893b063f188c0354265846a252c4ad86e9129a150406a8597001e002400685950d060374687810301fa24dc11c827509c60b7c72b86a50d5a526c5f984ed12aa18d4263851110f6220497587f7092209940e891a484cb10b43f58799042a09a415186611b3e088466a81c922b508d64ad894d01aa165c00785950892110c13282350d5a253c213829304ae0b569748e56852725340078103127a18ec8f091bb0482437a132c95b129a03542cb800f0b2a1a944ab82650306395c081893d0c760a4c3048611269e24ea149c4490b2e164414994710c5d09964ab8449129a165c00785910c4e2554305863504ca0a4c6998102852747ac8e2825721ce090449e4265801e03f4468825717b2439a11ac00f0b2e1124221894d0986256c06a8009001a1a0c34f949b05aa08d44aa86350a2221ec97587491a7624ec13280fd11a2095c5ec8d3f04de437c229810c84cb11245f4423592b6003c00680090d3e526c4a680d50306099431d82351279099613e893b001e0034004869f2936165c2248443129a03541328103127a084486191e117b2121446891d9050630c46a04265801e0034004869f2936060c06a823584ae094c6878303060e24dc0de819d126503560858597001e00242c8800d0d0618cc32b92ef030608d413e826501aa25344ad893b0a821ba414984431296130c18f869f0a9a526c33c82d506a21b5443d887f0e920fec274866d0cd203f446884f1209a3044267817d032624c21fdc54d02161d5c0b2894507f21054289871711350c7e2cb85951fd21ab2149c265046a4bbc085800f0c3613841498def08e10a4e270861b021600242c8854d0eae19e40b2834f16f503562cb865701aa0bac11a859505261ab415e82948527003c2cb92ef0cae060c06a82eb04a203f4274826502161534127c16504530fac0ee40d59a7a0994977823504fa060c2cb86570c66042c00780090b2a1a0c114830305420b2415e82510d5a037407e854d09d219e43ab87ab27160eb45288a0d125a2a94169851701aa2b7a114c5970cae4b4418f92ef046a09940858597001e00242c885950d5a153433c83fb02ca1d5c209834f0f5635aca05829304ca16542cb86ad0a9a042c0b2841307f21d5c9778679046a060c32b8633001e1a0c11480dd01fa093c0b0820319be52441d68ab3159226ec53f8aa5125a130c3778d9a845310542098183001230446028193037a00ec11443fb821619a4366431f84ca4bbc0c185970cae042c2ca831f01ba094417186ad0a9a0fec209847f0be90fee13292ef021616542cb865703060c7c06e825105c61ab42a6867906ce0b346088177046a34f40a9827d0c6600242c886830b8a0fec2bf840f082a01841a7803b0f4206f43748bd319a621d42ef81f687f74bbc08585950b2e1ab42a6867906ce05dc69e815304fa18cc00780090b221a0c0b287ab075e13a42708669069e00f43d086e917a621d40fb81e907f615160e8904c87f728e4a4a89fc863f4bbc13285970cae042c00685950dee0c7c04984150a8a19a41fd81648a8b151411a46f784ca4bbc2cb8657021616541b3867907f715341fd431fa5de08d4132831f02ee34f40a9827d030618cc08580090b2200342ca86830dee0f0c6de869f179615fc20a85c5007601843d086e905c22f4c43f88750eca07dc6a185df11811e860048591069e29fc5348aa506563a2a37bc2650b2e195c2ca83af07f74b44356431f8216104c2fa82938cce1b32132c00d0b2a0f1497782350b2e195c319800d0d061a7c13282cd060e0bac04d829312b6251c2f189368527060c14981930b76374a149cd3d02a609f4149889514a22a54506898513d607a4041831f292a1d7469c431f9a2a34640b181a327f90a4e0a986e917a621d414985e303ef26fc4b186f703ee07bc4ef8c1d13110a4e51a89fb12e627440f4949484cb08d434f92ef04fa060c2cb86570c661a0c12880dd05260c7c0a98d3d07f6099437482e117a621fc43a8765027e01ec0ee8e4119fa0b240b081e50dee178c51a949512e51bde4e2949512c509965288a0d125a261416982a30592099437b8c1d1616158a37bca9502a62b246a2875d027e01ec04181dd13d50fee18f823525de060c34183fb14a224b41648161040607f42b1c9bb0abf06744f543fb9a7a165c32b818304a2037431982e117a621fc3b2813f00f62e445ae8e40863f4bbc11a827d030618cc0078009001a1a0ca4d894d12b6241c4a3893b05aa150416486d502c221d418f8931040607f44368932863f079437482d5292a05642ee889b041a2542149c5970cae4bbc0c18251046a1a7c14986830c6603742af8541063e003c07e92ef001200341d6949b05aa1b5443e8715128e003437b8c4b003600c4498889b012a10040fa81dd015a020449b42938c6608d434f85970cae4bbc0c1825101ba1a0c18f800f01fa13a40858ab312b62a5414984c3154a186c03086f7073a11da149c69f14a20b4c34182a70b2e195c977818304a20374559854302761d7c3d08293259a1d7444a815504722f2453f851b07f62b7c09387ad008a214c6af454582161b3218fc31f1566256c5288a9514d2150c1698357098a04ec24987f70ec1) (ReplayFast.packedGroup 6 0x33544ec81e503b5046e09d94a70ebd03560b081df13b102162cb800f0b2a03540c3808502362acc11a8257143a090c1228637155e060c14189ff04fa1a943518287269e13b430f844321622d0410b428384ae2874122824307f508d608d8ab301aa165c00785951a1e040c07e89d904ea395c3528a3d033a269c60e85df155507de4f5863513c507ce52886351491046e0428187046a34f406a81f304ae0eb418f8283099e18ec2af81f70c12046c34f861b143e286c26184270a1613cc3f6845b01a61bc447044f38d061fec279411b84ae0eb418f84cf0c76157c10d81f70c12060c08585970b221a0c3178a2709c2046c6198e4511c2244c0cb8bff1445157e31d83ad063e060ca3889ee899f095c1d6831f0306165c00785951452090c12283fb141a4d3c13e861f0d46110c16a822a87f71bdc84e4283830e03540f98257075a0c7c04285970b2a1a9413e8283145229441088a0c8507061c06a81f304ae0eb418f85950b2e1ab416a86a504fa08d4007863b03ee186c22186f104cb095c50d89ef1c8a23840698b6483ef060c12b8597001e00242c88cff0cfa1d4472284e106a2110c6508a1a83e7061c11a8d3d01aa165c007859501ba343c08180fd04ea395c12986a5059a0c0c18381bd04ca0a0c14981f704fa07cc4f841f78526086c0f989c50642177c51a9379148907ce37485a302a604ec3b1875d0e2a20ec1fd81f7131206445f8802f0b76006c4e488a313be07cc0f8840b036e02ba1fdc19d0bc6177c4cf9379135d0a4e2b18a5084cb133c13286350abe2942132ca49033a278a051c0a3043e088483a40a397ca40e2042c0d5030e028c13282931a1e003c07e810304ea395c1298303060e0fec2ca85970d5a120c0de84cf001e03f42cb8009001a1c5c8b291dd0366110ca5c802b010a3cda38bc00f01fa165c004800d036a06dc8b08f19088652e40158085a82e02f404244cf937618d44d943fb8b2a165c3528483001e13a45f9844323ba06f48b0919d036a07444c442938906122c00787ab217909960518187046a0354085826504ae0a4c1b38369075a0c7c1f78678875b18d431c8a28863f2b3c31d8a248527095c85d831f1c8a28a431a86f11449099606a8597001e1654687810301fa09d472b82530d5a0c0c183829322be0eb48ea81bd036a2622051c18701aa165c007859504ca028c687810301fa276413a8e570d5a0a4c1d6c1d12335028e559810b04ae287431b831f155e0d9c1b4818309ca028c3c18aab03ba177c4ec431fa176091c8cd42d586ce13942674265846a2acc0c380d5001e1eac16a82651a1e040c07e89d904ea395c1298a3d06060c1c0ce81bd134d09965598257143a18dc557818304ca037c84642d58012164414f8257143a18dc55784e109d2139454c88f114b60d4406f90b906260dc48608673217d0a7e2cb800f0012164407e84e309ce044c2748be915320d445bb89ff0c5a341c4bb4265823623c20c3c18701aa44620e4c10b1865061e11a80d5001e061c0e482d5053e0a1c0078597088634f4341825704ca28a450d8a1d1c8a2f4c43f8765169a0c7c2428427143e0a4c90191b6863f480c8dd42d5801e035416a41c9801e03540e482d58472040c938429386ce139c26741c98b2e003c0c3844301aa0724193913c839308d406a86832212072497881cf075a426468789ea839316542cb86ad01aa003c0c38443227a442427682351a7a1a0c7d08b232266072469c876510fe2f4c51482571a1e07444f541c994a236541d64187846a34f42cb800f0b2a1a0c0c382930d4a07240818a29143a2f4c43f888110ea1d945088d4f1c8a37a44f782a305c21ba40a98b4d00f64ef412d827f260633540e581f6856f088433041c98b2a165c14986ad09da1a940c38449046a0354007868304ae037468780fd04ea138c1298bf3059a0722159c1d11389072669e8153075a04ec55989eb14a22b3c3b0875d0dda131c97587f7092210b43f58799042a0a8c13487a70cc20724110915a852703540078293053f0b540814293850e061c11a8d3d01aa1a0c12b8a2917a621fc3b28b4d24064422132cd3d04ae28a45e9887f0eca0b8485b813f00f6073c14989c2830f08d40a980d5001e08e416c8103053e2acc07290b704760adc1fd89bb0566061c1328a0c856742a40da81af1aae1a0c304831f15a60acc9ec86b687f742dc00682b90e360c1418382e5037627ac0b681cf130a3e2c4188190863f42a415e829521ca0c1c0da92fc856f165c2ca86a514a2084418f8a0c853f1a0c1d680df01ca0904478915b1bd21bdc4ff429385ca077c14a4265856e0a54182822c846b0354341894d12b608d44a5826504ae24f416d863b0a1a21ec3a483fb05260a7c4688bd9099209843b3810f216e42a40be821f126224ec13c9470853f03544ad8235129609941fd8293129a1a0c12b893d05b61434440863b0dd237a449d871704ae24f412e8d55216e42a410e8cd5039206bc0bc8937126624c413f829e8e2f253412b893d0c7609048ad86f7843e0e02149c94d04ae24f431d800f21862f6446884e30dee476424287ab05251bde0858e010a230da41f7816487f72534341895b01aa099412b893d05b61434440863b046a252c3748597001e002400685950d4a526c1fd8bd911a237a449d82a304ba08446e091a522d2)) (q (ReplayFast.packedGroup 6 0x120c85e938308861a5c22486292182211c80644cf848623845128a1313de087c110883d0b4a524c510445b8036165c32980bf04ba003c08180850b2242a484f90a5048624f44708a2512ce150c264826f111e196c3a290a70eba0fec104803303260d9c13c8de70c52428c34b938287f724f400688ab1a86270c1798c9103fa02540ec43778b2e08d432980bf04ba003c081800902ee0a0c01b803d053e0ddc854909f214a090c51285a7144208346824377801e040c12e82830036165c329817f02f6438485f8243127a238451284c9111e4d2442c86650c120884a23429f801e08d408180bf010a042c14f85b302ca08ac2a79382853f0e4468b822a85072e741bb828284bb39145ec88d0846b02fc042810b001e00242c882ef046a0c5412d818304e609c413a80fd04ae18cc36b816503b6130414f8d17007a171c97a81d304b90a7e2cb8591053e16b42e384df074218b41fd8ca113fa25d46b88d1314e50a7e26085970012164497a825d03a600f41cd84df0c5a0a7c1fdc2a30a8a252c07088ee853f16442cb862d194227f45508a9d1ae2169c62a41d3853e074c5ce837782fa28020e9ccdb1d220a8c0f481d103a60ddc0708955127625442d3919f043a179a1bbce9111ba23ec47b85a715e2467c42d821d19a90a8e49b80e111b10a7e14182a301c2255449b829f12a10a8e47d88f711b20a7e2d381d122ad0a0e5ce909d0302429212ec93111a6258c070825d03a2427212ec8d312ca25fc2cb859104ba160c26f862d12ea344c307901684bb42fc10f8b34846b0214177810b0b2e003c004859104a2094c07e86d70c8e059427394b909c6044c1b38be906a22ddc31685c7023625fc4b2897512da2d64278860f18aa1e441bb906c823716442cb862d00120d4408d84f1176e296208dcc530b22165c316800906a2046c4fa8d7516b1046e2c885970c5a365c745821f13fa281c22a84510b56489a05fc0850216165c007811b020603f4177827504a61b5c05f816529720a7a05fc085001e046c08180fd04ea02fc4a682ef04a618cc3238aaf046a276416e83f90dda054c00682a302c20644150897704da09743868cd50e2a216c16983fb15560a0c5cd845b10d6296a1fdd4930bf622ec52d80211bad0b4e2c885c7083a1622151c9d905460b4c4bb83fb08b617cc2c4445b83aa0bfe17f8181030a3e921fdc00d0176024a17fcfaf02fa3f02169c30f13b22534004800d09ea08241018195155622ec04989a716fa01f453880730ba2016477442a3861e27647008239129a164400682a302ee13d410481951176024c2e0807d06d638bc6678e3485472764700894d001216440068977050617cc5f584130832296c542809b069e2f840418e36850725dc55785911556170c2d381d11d3d08d61fc8239001a071c0ee8de503b607fc100807b10d602544bb81e511762aac52d83e304da2f8c2688021192e062205fc085001e046c08182ef030e276405f80d5039707540e88fb881ab003415140bf929a0214007811b02060bbc07e827504a6061c4ec82dd0c8e2abc34180bf147a1a643508adb15622aa44ff850f055e183429e826901a902fe00d83f9155e1bb44a6815305a60a240ce89a71bee27fc13481cb02c2079405f870d11761c546eb41cb93fe2abc2cb8591058e2ac4314860d05fe40b20c3c28303b5046e4a680850b2e072c0c386d904a22874329823502350a8e05c8092850702fc004800d03ba07f4435803a8237072c04281870db2094450e894d023628f41698283213e42b40e889d903b624fc0fe81ff0402269c4bb88bb155606d40d8825f02fe1c42141c11b147a061c0e580850db2094450e821113fe422c0e88d2f13b108d606f8282830f095c50e8235287a061a11ac257143a061c0f7d08b048642620e5c94d023628f416981530b2e00242c88305062a0c3412d8183155e07bc47881cb13fe09c413c8a1d17b2194c4bb825d046a0a9c15282a91246269c55881bb00c6307401b85c314b909760f481db13b108d626a86ed19aa2d2c42d801b14ba168c03586090cc9072e0f788f103062abc3768315060a253408d8a3d05a60a8c0e5825704e618cc4bb81db13b207a42f385a30b4e16ac55585fb14b5072e0c1811b147a165c50e8653039507be0c1811b147a165c13a827b143a194c4ff81cb8422061e88c908d048e43f208dc0850d322ac408d81cb046a2f6447881ef030609ec0c341ef8236021434c8ab1039608d45ec88f10c124d3c4ff8611277a2a620e5c94d010a0ba43508aa90a7a1a64558850f0d06072c557818304a2287416c947113fe0abc12e80d48397046c4a6808505d21a84554853d0d322ac4287868307f628745ec82d904c623c40f780d505420abc11689fe81ab1bac0a986b910ce21cc3ae8cd5027a079403d81cb01a907be375815304f609fc4ff8977055e1ae443388730eba335409e81e903de01ec4ec8b97134d0fee34c8ab10dd60ba40a982571822094413986330eb2076c12d827512ee27fc4ec88f1055e0b740f493111a7d0a0e37888f0846b095c60886470eb2061e557860d13fd046e4a680850d422aa434c8ab1030e287416c853d0a1e1a0c08d41878d422aa434c8ab10a1e0ba40a985970b221a0c12b8c1104a2191c3ac81db04b62abc4ff862913b2183415782dd216a1bac35c887303a2) (q (ReplayFast.packedGroup 6 0x25144a1889b1266015c33740a982aa15ac05487192596318c2e9947884cb0a7c2bf857107f209542078419083611fc1328e9106ee0fec4a5889b0a2a056452a43fb82a611ec1fd8a9d08de2a2223dca591392295c458851505ba36a21fdc15307f627544e8846f8a2a1ad21fdc15305ba178454188b50a2a01f458a437795222b142f089e6856f0a7c007810301fa09d41fc82b712ae2a8c4958acd14f6054c2a18513277e1bb44028a0925d634ea15bc5970b22189c00685950782104c15b83770216003c0048b1f02550dde48d8911124a17341ef42b7801e2fa407e429f898e130c55042658a8614fc4a342358afe042c004800d0b2a11bc61c83d3078107fe00787aa8333021400786330332040c69280fc8333003c3d5819883b301f47bc41998c66095c0508e01017e0214006822b033624f411a81990906099450b81d9012a02d45ca81bf132107667c081cf00fe270c45582f303fe0762132c257001a324420a89c30126073c7c041998456095c00690cf0332284c1ab8a17192210544e18093039e3e0a0ccc93d001a21ac20f841103323e0a11ac88b014238041bb80be833322ac03f8a16814302fc0428597001e08d408180a103320d9c14f84e92972194c11582650336222c15b83779c22122c19a91d0856f165c00794b90456066c50980090b22138c1a884e91a920adc85190cf218e0dc486c85c716ca05dc68d42b79436165c2c88483084e431450f844f0d2e189c86942658b2e13a4329800f29720d9c11580090b22138c1a88265218642a486f82b721990c4e1b9896c856f2d945f48451043e27f2132c0090b22138c1a8826523ea497c8ec42658b2e003ca5c8325090a0cd48f0422b845609948db848523750a7e042810b001a165466e4265890e122c8d8419b8486091c6a4419981420214085800d0b2a139c66e40a1810a042c14f80a106ce0e3c2d940a188f6021411a829f06ee168c05f825d001e040c2c880a10b8e1704105819904ca131c0cd4265833211ec14f80a1010a08d41bb80bf04ba003c08182b704ca0fea15bc29f010a08d41bb80bf04ba003c08190c30f563522132c24321aa12e464881d113c5066e0bb863904c6430c85b90a921aa198c11e884f0eba066c46888e70a860d5c09f855f008e073c325419b8cc621649a4884f166a043c10f801b056e064413c893a833311ec14f85a3017e08d412e800f020602142cb88e1144a06649c184430d2e00ac513846100d627bc6b8860d1a2620f20ccc23511c211ec512826f017e132449e85430142284c14f85910b8e17041058177010a0ddc2d1825d001e040c11581990ade066c50b8c9113861b941fb82dd060a01ec0c8813f00362d543b0419b86ae42ec8508b530f2e20f20ccc10b02ca066c24040a188f6021411a829f06ee168c05f825d001e040c08580090d0613cc13286970d42153c0b284c109be02841d0819911c2289450d8a27142209bc15485150c16493a0ccc5970b22189c11584cf107213d41898aa10f722a8c31c817d0c1a43540cc90cc8627133c189844f0486433227ad0c10486439a132c0bf046a0974042829f06ee003c08184f3045611ec2d1810b001200342ca8aeb078a0f0c26f80a1074232441e38265099e20e4280842711e62adc4ed82610c7205b486184f52151140655087b911de18e4131817d218613d659a8c6b21990996115893d143e286c13284270436172485144cfa1be090c85e44818db619dc23fc00d08fd11ee0428235053e0ddc05f825d001e040c085800d0b2a11ec66e447f83b607740ff809488f7165c007800909ca1384050867306ce110c5b2806b194227f46898d7086ef042c2cb86d708fe194a14fc0bf046a09740078103010a042c2cb80090b220a7c0c183770dae059433486a709ca110c1a8845b19420654141897486ef060c12e800f0206165c00485911a1252f433f836709c208ac1a8845b032a0a0c1bb896d1902397a22dc009289d0dde0ca828312ce234c4b6883904862cbc1b990cc853f02fc11a825d001e040c2cb865306ee0a7c0ca8967126225fc46982d9098e18e41318e6b218642dc85482b70e8a213c0868661043e18240358964856f150c3ae87f5027e124c02381cf161d0a7e2cb82350ca602fc12e800f02060adc14f836707f71eac11542b780360ddc2cb82350ca602fc12e800f0206002422d84cf21860fec01e80390412064c12d827909021324087934910b213d423d8a25056e27ba27ac955056e24ea240d0c311ba087c80c447b8a86132428043fb8b2e08d4329800f020602fc12e84cf21c2430c1bb845b0036021427984f521be435423d848107f6259c49888d304761406280888e87f7120423d836b003600cc1fd823b0b622554468810f2692216433086090442158c49d45b18476120423d85e70b6223ec4628823111e1f243a2835b0eba39822f3c23b047a140444788970abe1d8497586610c12088446e856384f24f3c0c9455f827e350c03f88d9192223aa280c23d0a010fee49e88e1144a0fec1378890899f006c1bb8597046a194c05f825d001e040c04284cf09e613d46a48243127a238451289670a861324137888f00662e641fd44f582160e442d944f3801e4e0c68b802a899f08d41bb845b017e09740078103010a165c004859106ce00f401c8209032609e426790bb217e) (ReplayFast.packedGroup 6 0x47c459411d82ee002401d85910b8a0a7c08e872903fe22ca08ecea502390a7e7968f2302fa3892132c177001200ec00680771132242c48d82651231065e341803503da06242cb8653009202fc35e411f9776016c44f410185ea15fc2b88cbb295a02e408f40bf82ee060c700857f07f200242c8800d081e105c20d85c500761a0430481010f0201bc0728481017e1bac28e819710de4cfc38a829f00aa02bc08f8586853f269c243899e82030bd4006893f091901262ca800d053e012205fc1bf017e2a42024c59703da194c085800d0b2a1aac0248417179501260c48035001200343418049081e10540388cbb00f602440808a31139a06746f141018012003403881bf098604044858b51125601642674101837e040415f89b6820306fc5dd8e4d056a0404267c1f11d4a1cba261c1bf114622b40ce889e820326bc4858bbb188d02ee44f801f11a901262cb81ed0ca6060c0c48633006a0bd42b88049083602ec67b810101ba12e44bd897712e225cc4b689090dde14fc72681550d6912e61048c748177380405d80b9016a06440df82d28093380401a82f500920034246c0971975121e4cb853f0f5d12064858a6d1729012600481db03ba24fc0fe804905a502fe55889b7017e299a126c597049911ee0da8ed085a725dc4af8973017e25b215bc20103b507b601a857128a10766004827f033300e40ca411d935e17344db40e59176227c45a88b1017f0d5c5ca40a98d2e37d2050c5ab2381021611e929a806b021405f80a10afe38040cc80a9023a060c01a82570cfe0394378825c81cb435407283771f1611ec49b81d90826108475141d9a16e42a42c881d907c6103c208841506da33b42e2876b1ad107661f289d081cb15c417986e4806b04740c180a90142380405f80850db2191c01a818901ca07b40ec82a983fa076a0ecc4150822103c1fc800d0b2a1a0c1bb8df50d2e1a840ec8951128a255c2e6909483b30b4c24082a903b22712154c54302a63de403e89c9139a279c26282a9056d12060ec89de85a7150c0a988b31162231c45684c50552230415bc5190dde1734a0286ba83db11fc1bb82b7128e274454486ef03da0b4c0ec88b487f707447be42d3942e274416b8153013a082463c819102c2131400d802f054223ac6e682611ac10ade23f837707f20adc0e9841f041206440c9801b005e168c16980831386272446c84c5294a1d3c6e642d3926e17844a841d383a624dc040889a856f00342ca8f811efa0d5c0e88d911391074e041807f11450396054811d014202fc70080850c8e00d40c480e50de22c1a072c0090b223504072841f083610542e2834f050625b45b3897281cb00342ca827b001216442e28cfb11a622744b680e5003e103c7338e63069e30920c4c00d0b2a061e2098d6281cb19d446940d58306062201ac085023a191c36c81830152028405f825d1a82006c0c380d5006a00bc07281898b76319a072c0e5126e226c4a881890bc2251a0c4c1eb07f2003c004800d0b2a1a0c20789451bea1a5c3508957293614642e682a90d7621bc38a81d5015903961fc800d0b2a054c2a180e51386288450988ab0dde13142468715100e178450b840f142a37d428c8697144d035606a8009090206240e980e51386288415b803b082a178450b42b7801a165413d41d3801a165449e893702da074c13dc4111b21074e4a88591128617142d481d51f8106260048421083a00ea08ec0a90332028470080bf010a165c15b83fb023a1b6432981dd04a209cc12d827104ea0b4c1518b0703120384264893103a6104c210841d128e161c44d894306ae020471a4189960e0b4c004859111a623ec26381d308261064210841d11d60d3c2c3853311ce0d5c6d78ebc823b0fec15b80a903320284700857f017e021412b825d031209fc08e801b006a00bc13d80e5142622ac243841316fe285a243ca13144a16442e08a21032616940fe91c11ffa073c4e1427b8242164449e89551286098c13d85c112a2169425c91c084f70fe42098c67128e168c11fc357047d062612b82d3090209ec00d8487127a255413184c703ba24dc0b681e9031247044a885ab083a250a25cc24123cd121e16980e5144a131c24381dd1385121e136801b0ae200240f486e5060e341451085a70312073c7fe427b84ae1204169857f023a0c54186827b2606121c07289c313de06f44c8816322b6073c7da4487927a24dc1b7816d22b606148e043fb815202842b883fb010912064b380e512610ade05480a10ae2021415b83fb86ee0bcc1fd42b783ba0adc0548199014238042bf80bf0902095c86190a921aa42dc7c5847b008e270c4e2893713c60b6413182110a86131c58789bf02761d84a558749021e2362240c2b70152028405f80850b2e1b64329825104e6096c138827505a62c1c141893111a625a44b289631106072c0ce8509043e42745738f7a88f742dc0e78f8a88df106c1a743fb8b2e1b940ed8c110ca50dde0068093082a026a15bc0a10b2a0034042829f8d4237d2054c0a1015216540068df484cb01640ffc0211889048626384c514c502a6042800f02060bbc07e827504a6191c06e819901420fe405f800d0b2a1a0c34b81ff046a0a7c13282b702420f041148c290826104420a81bf1d2202a44ab8a7b1b3626da054c12116c6002405485431296)))) (q (q (ReplayFast.packedGroup 6 0x2d64503896513ea15162d58e7a8a6732043f2896c8a3b413451c89a3033a2752261c8ef12ea007445b448da09a108c0e8896288474134278877f02fe2d641d08c5484f7137c4df854513f909362c885c7001200f4469896512da160c44e801f1691047e08f830d0313042c983411f861a0c540de8183009200d4085859700121644006818904f609c421183e30ab60594126811f0d9a18b418b8d2d09be00f42e3848d25ea01bc261858707c2040470e8e1f1c32385c9268e228a3723dc46a85cf11fd12360458e06849b00d4211855b060a052c12686e4884709ec1388189061a060c02480350216165c2c8800d0b2a4f5421186290c5a12040b284df091a13d634b83c4891b0c540c185910b8e4bd418281db1ba512062cb85950aa215743564423806a0c349ea827b0216165c2ca86cd023e14dc12693aa875b060c12d892115462a8428e860d249d0b4e645888911dd09ee1868305006a165c2ca827b0aa215749e8427b860a00d400794ac83130c1401a800f04e603fc0c4827b0ab6313a13dc00d006a16546bc8035001e09cc18294ac847b27fc4f7819b045507fe0da8e3283130024007827904e603fc2cb81830ca605dc1868315037a012401a800d00de06242ad81ff020214dc0cc8f3b1e4e3cbc7808efb04821e5a0ffc183060a042c2cb8591075e0f843728dd1062e18b20c4c00d060a00d42ca83c50a06052a024c1890091048620983c0823f0c34182811d8b2e165494a404983fe047c01a80490afe04740c181210b461a042cb867f0cae0bb412880f11c0200242c8800d081e105c22d8195047a09f403086c106a2058413d81fb19ce025c728848d190e239c44b88d300422f8213dc0090b220d442d18195001a334ca0b8b5d05a6120462985a9190e239a11ec597001a165435286a319ea4f5404b830f03b5048608f83d5024105e618193148243047c20b840f006a012408e81831c0215fc2c881bf01ca04840bc827b0b8a1a0411e848100aa0aee4dd89af0bba267a0bcc049023e103c6e94121824209ec6e94121837e00242c885c500760b4c7908e2302fa3caa08fc035009204740c1857f0b2e1a0c09086570cfe19f40bc823d037e040408f85970cae0fe415d8dd308220eb42118ac91556230452f8a75144230d449286e90a820564262850d0a362eba211c5d114fe177c4e643ad9eba3cb479b82430ced0aee006859509e60f0208fc9bb135e0eb42ee84f3133d0406080811f133508f608585970b2a04c436082bb0d4905e62b880090b2200340398071058a06f4183820303f605342e28411012d04860068595078200d4176857107d6053208ec049006a048400685950d0608f46c880350092165c3278121063e06640ff8683047a374c13d858905e224fc0ee8009001a108c01d811d00de13d4299858302f22b3c2ee8ac08a6747048c78ed51eb214560be85018366376a27ac00d001201bc48f88b514ae2a34544899f00aa16947ac423d8b2e193c18f81ff1c020f8c2078411047a13ce04881dc847b16442e08009069e06642cb864f047a47048d791b706e229a452f84cf8bbe272211ec0090b220d3c0cc85970c9e08f4267917523020dc40e889c8847b16442e081990b2e193c8f381d113d627644f189df138627242a08263047a509c5cd44cf8b221704004834f001a05fc2c1827f0326080c03983ad172a493490581b71e850eb64dd89af0bbe262218fc2ed27c106661d6831f155d04860248035024210546e9814f85e24daa090c5970092193c2b88035001e002409082a901fe133c01c839f04f606640a78305060e064a267c57104f606640a78305060e06421d6c3ad156618dc50e42a985da516213dc2f105510486006859504f62c1c02484c3024212fe0bc8ac10b52298a0bcc5a70b56297a090c049160e130c2c385890b2e193c76a812111e2240c31a88fa82433a3c74f81791c023af42cb80490c9e3b5457b83f9006a12fc55788c5144a122c1768253024221540e781f6897f3b5402484bf119618d445d44bf9d3e3b5457b83f9006a133c50e82ed04ae094c06e8855097e073c4ec44cf9c023af4024857107f200d41d6848b05da12fc03d814c898716242cb864f130a25fc44e897711a6160c4b68635003e3b52135c26f166906660048591001a025c20885c10331048613581f5015a12fc3988aaf0e920484087448d83ba314c243c97b12c609962f0897283db003c004800d0df501260f680490c8e06242c8800d0b2a09945be8b810b81099613283d3001216441a784110d7911b6485898d019e2352132c00d0b2a09ec132411f8202047c4854265801e1eac0ff81ed0092191c01a8e010afe042c132846d00d6002440b8039032a046c44e896d12ca234c00f8b5884cb07b402486470afe165c2c893b303da0124323857f04e208b408585970b221b0465541ff8b2a003420d8aee832f06d478f4101820201540ff41019132016448d40a990e206cc0da8ef68093165400680a9006a0bd40248cbb0202042c0cb80b50255065e0858009001a0474039812a823b042c006840f012e522c0ed410182162d0a05fd21906e63b42024c59703da194c0c18189006a003c004800d0d06012405f811d037e0404038411d8d0600d40f681890b2e194c02480bf02ee00242c8800d00ee065c20884150b8a099408e8bbb03ff) (q (ReplayFast.packedGroup 6 0x4c22042cccd010908de11b8e17043e385211fcef1036640d211ec241048609aa11bce870366386a057c24104863b5a042c2b103e201540578e19010a386a10dc009007216442e08195037e086c4b688d312be22742c18909003e0154711421b837e16442e080090072161c62284bf1d3e3b440db8885036e1eca0ddc10b025506367748f231e5a3d5c7a08f4907ca49320a7c2d30b662442096c0350b2a003408582330aae13646c88164823f0bc40ed40f9806a155c085800d01f2309c1768c11023e08cc26c8165083e370a08fc03501f2095c176825104ea0024138855704e6042c1858649184e003c006810f02ca047c2ba84b6823f0fb41b2410f8b22171c2cb84d70936125c067c62d016f046c2998964806b003c3d580348147028c8eb823722bd012605191d6806b165c3418035023e1204024810b02ca06ec11e810f06ce1394327800f09ce11941b484f310420e1c69686330b220a6c316827b016e033a087c0350ac60bd42cb8683023e1204024810b02ca06ec11e800f0c8e194c6c78cbb0c6613042c882a1016e23c447d8269019e13ac473810f055a171c4698c530b5604b43f2821f04462edc18b918c825b324c6c0410f91ce002400d803908b6022c2d188eb07fa08fa067c8fb00f6042c26f88ef1a76215c38a80cf1bca029c46c88f70bc223ac045889715ea04b400d804f0a5e04ac35a40cf91f6137c477860f043616442cb862d11a6108c2d6839b16b230546ba8181231902de10d803505ea165c341811f090201240858165037608f400786470ca6363c65d807b0c66037426080090b22099c06784eb0c5a0634168801b07420e6c01b810f016e053c9a48d05091a216454e8aa115e225d2168c11f0092042c2408165037603743418035047a18cc65d807b001e191c17a85970ca6363c06784eb031a086c2c8862d001a16545ac82d105a6034c09584c300ca022c1e042d184ce1304086934910b20b4469d866312ea168c62942d1843616442cb862d154225fc21185ad18a5063613384c10216029c1688191032a14bc18782090b464c1c169810d04d61d1c966818c85a3099c260810b003600cc1d0810f03261d1c3a59349061e080c966871510b24c1c169818d1a762a7457a88b6831b2a8449488c51366145c3a640cf85ea165c0858165047a003c32386531b1e32ec06e84c10b22137c06782ad08b6063433042ad8b2206440ca820b0b81033e319810b0b2e00242c8803d0b8e0b44531896d055a314c2c380cf12324c1c5ae8733199211ca168c21b0b2e1644168802318a62d6415680cf0c522d7449442d192fe25dc156801f113a022c4b983570a7e124c3fc87f5266a213c51187a912122d744c142ad84ce2d6408786092692216469f42a1806a158c17a85970d06047c2408049021605940dd823d001e191c3298d8f0c66037426082ad074e137c1508a0711ba27d413782d1021e4d2442c86630b4616ac22d8cd685a3006c011801f12ca229c104819085430124085848102ca137c01a82f50b2e1a0c08f81bb047a003c32386531b1e18cc06e84c1001216446fb822d15b601ac5c38d2f05420b0416186090d7600f42e385e71d22146c1688a6312fe395456042d182ae34fc137885110b2216c99f9349021e1adc63e92cb00462c7451682d119a91ade35b8a67158a39544c1451b91f6236447388cf11a623dc471851b02aa102416887528d7716440c986618bf217021d3c29b13f90ab601a856305ea165c341811f090201240858165037608f400786470ca6363c31980dd08920a6c50384eb11ba0e9c6f289bf055a064c187820327aa26340ce89f0855b042c2d183a104d60644643830f05590e9e08f800f006a1204024810b02ca1a0c0dd823d0ac6191c14d82f50b2e194c6c788dd09d6164431689650cc20e9c2d68589056e09ea330c009073600dc0a7827a874f042c0048591074e314c1a98c8712220f64095464785ea13a432394ac8ac71a0c01a811f090201240858165037608f42cb80090b22195c97780f109ca1384336866906a2116c03581950a6627d44fe896511ba41342788c531c1a05fc2288455244d14ce0ca806b001216441a88b590a66028c3308a590ac625d2330c4f10efe3154286c37512d908f62cb800f0b2251d4a2880ff0de6208427494b909c6044c5f485b116ee171c08d897512fe259c4bb8965130a34ec16d933b0a1906ee01a8049021612040b290670b2a165c29b86a502960c0c18382ed0d5a198400787ab0d7652241d7823d0cae2d74004800d00e206ec0808f14847b14dc2cb86570216002400685b103321394270827d260e2bb40dd810104791aee29b814b05e20c1c35cc5f91ba51a7e50b89c30bc628a2330c03509022c8c0a4429b8b2e1644035822d0d82189a11ec0090072003403786610d3e0a6c11e82d307023bc214dc9131322284c50d88ab0816034428b801f05351ad646788d500aa225a34fc6611e02389c0838efa8cef183c5a3466191e22384330822a8ceb05640ab88968cdf51d407f466183363c041208f3a8c97079c61545e7809217265c392f48b670b4c64388dc88e70d3c23945b18c6613a418f8198890300d400685950ab635e208fc11f061a0c14024803502164f542408165022a052a2b5c55f0acf161c44e856711a5158e0118bb71aea23722afc5910b8e) (ReplayFast.packedGroup 6 0x74c01d80ab03ca0c249e841e5927e01c460e81ad00fa018435e40ab806a042c004800d0aaa059420b943080c302140068093006a042c00482330aa600ec0b2840f0156018417f81d5114600844e44061801216441a7800d0126079425f818300c208d44a888c114ea297c5648a9d0a922f8437484cb06aa20ca11ac5a9099e29a20f2c0891d3e305c75940ab821600d400685950d2e2b9203ec071058e30740df804f113a4dcc4bd840d03f20214498896300fa02ac396875d28161a5c4bc853d1fad07660e88fc080e306fc0858009001a07c40b2807108324fec9cf41d3801a02540ee808f05fe0224716817f1c5d01c608581f102ca021401a8597001a16540bc807103a6103c04a8b9703b24c2438d86a483b3103c5be8235040607640c94071837e07c40bc810b02ca0fe40278085006a0024006868300e20b140de81e5062a080c0fd826526124efc12f42658b2e165474d86a484bf099400680930b2e16442c4862904ce09ac142825f14f227dc2d3827a850b3a444a88ac11182280c562815305ba09b405582af2535097e2cb85910c52097c5048a070b9a169c7fc425f84f6169c462825f159909ee7e88faf04423fea135c9bf13be279c451825f1399099e085808f03aa08cc4df89df13ce27344f189c9097e14642e6880e84cb24c444e8963130625c44bd896500fa097e15785cd0e5d074e01a84d903a5093620783f7047f126c0b24235801200ec2c4800d0126023c11a8486846f09944bd4235897e02220f8c0350b2e16542a58d9883a700d408585970b2a105c1848d9902c9023e0e981d513a1022617f8e36810b165400681f1010a002408580350aae02240478dab016d023e044808f19ea021401a855702160024006823502ca106c11b8077029a32ec1818522846f00d42ab808902f2053211ac03509b2137426d857f011202142ab8591029a0c1418380c70cc2116a0f8c089010a00d42ab810b082a05943a180f9893a0fda062ca59153a0aac4fe8aa10b4a0eb205bc16509ba031406182090615023e04480350aae165c2ca814d19760b9c3564089810a00342ca808b011213d404740b3848232844fe82111471023e01a823509ae165c26d85910c4e137426c808f18be155c04482f51a420214045836500d602cc15685c7016d02ce01a823509b2164426d84dd011e317c26b85970c4e01ac07c8285032a170404280b3047d023e0df8035046a135c2cb84db0b2209343138089010a022c0068595011e01ac0dd82cb0d420f12047c035046a135c2cb84db0b220934313855701120bd469084d9001215fc58d84dd098203e4341825f015208dc0f888d5132226dc4d189b312162634130860d209a090c04741f1806a08d426b84db049a137412f80a903e1097e0858130846f165c2c88627015208da126c089010a022c006859509e908de0a78236847f15fc2fc4237847e2fbc4d14089810a022c04482350afe33646e94235810a022c01a8557021600342ca81c99b56059205fc5910b8212fc05f8e8a825b16442e08195053e160c7ab4085806a04b404280f3298200d426e8009007604620c4c00d082608da042c1c9010a0b040c441c9810a2d74042812d006a155c2cb85910b2a08d412686290392099c352424d806a135c0858597001216442ca812b186611dc3558bc5069d08d60048039006a042c2cb85910b2a18bc9838c33061e0c343528191188615aa042c12d001200e407c80350aae042c2cb8591001a0214027807100de0934135827b0c5e08d41038419037a4f0c0b2830d09b614bc2e34235829e08d40f2820304bd09ee01a810b0b2e16442ca84d702ca0f7420c8b7b284218a421881830d4614bc32285c50cfd09ae126800d001202140378071009e04b407c80350aae307416381bd03ca080c12f84d706b1097e2c885c5001200e40a78c5311a6259c4bd896d113a2c9c1308409286d09360068009010a01bc5c3938c8153165c2c8862700d5021604280a900d508de15b8096815302140968009007208dc2c8800d0b2a02a413e821b0b8e2e1c9e1812125e902a601a8557010a2dcc0968009007208dc2cb8591001a165435286ab05ea02a49848627030e2b8a054c5910b8a086c32292c4810b021405481f0846b002401c8591019e170405d81950509033e2c8818309b60932054c0a9019e00240968039006a164426b82350436060c126cce50d0108d601a85570216135c0b280a9019e002409680390b2e16442ca821b0306186c0c885c51612191435286a315c208d2054c0350aae042c00685950152135c0c381648153053c0548084819f00240968039006a155c08585970b220034183814b029a09341058201012e104c698816509ae136c69085c7019d093618793d5006a155c1838085025a042c2cb859504364c2435286cd0c3607c60a780a88177002401c8591055a171c629824c810b06fc042812d001200e44cb890b017607c411b895f132e16440358e4301a2268c30f85c70a8a26ca0f8c46d1c85021609680f9006a155c470826b11ce225c20588cf001200e433a805503e208dc469858704be021211bc279170e06420f8c897119e01540f881ad11ce102c00480390cea237411b858711a609ec0c88305061a060c0a693d511f601ec47186ed01561c545c9427b861e07f49ea8dce84d706fc46a426785ea))) (q (ReplayFast.packedGroup 6 0x1654017806f00b601cc03b8415017a0f0c01a855302164c1c5ae83030eb6099205ec035005e154c085800900c20034037805b00e610540b284dd09b601dc1198c5f017a0c0c18682c105920ab4132810f0dc9033e3218e0c817b0024030800d00de016c08585808167003c07d893b13de27f446e80df1941018e04681dc80b71a0c01a8061005e01bc0dd805b03ba01ec64a8009021608cc2c8834f0aa601ac0319355029e1374127406380d604040048591069e3bc477c8eed1de62d84191927d131a229c4fa891113ee207c15881b5035e0cac397861680b706ec004810b006a00bc119859100de0d3c2a98061010a003c05e801b0166059426b84db09ba018c07d803902ee01ac05b814f019e00242c8834f01b20a140968bdf027a0cac02d8996827b01ac4fb8a150cee29e2096cbf5123103664c4890f00b62732067c0d91de6074460c40b3882a104c1bb8101018a26244ef89cd0ba20f7c05940c583aa074476f40bd837601bc01a802f0aa6042c1198061010a02f4062806302ca1054209820e80c7003c26e80fb00c503162a9810b0466164406284131bda059426d85c6818b002408582330b220d3c2a985c5019e031412f841506ee04047908f3f1e563b9c0968323008e06d49fe40c58216059406484dd043502f60dd806f006a00bc2a9810b046601840428591001a08940ca8101012602f423e8191030609e42e084130fce053c77540bd805e042c01a82330b2e1654183830f062a0ab462186cd252902ae0fe879b032101be085806f025601bc0078085006a00bc2a9810b081e059426e80fb09b6135c11980090b22019401c80ab05360ab42b385c7021e2d6449d89ef12ca237406f8a5c815702140068305062a368c05e406f806a042c01782330aa6103c0b2800f010a137407d80630012164439183e1006a154c085840f02ca136c119806100121644006806f041202ac18280bd0162099a05ec0350aa6042c2cb824d075e2bf2055c2090b22064c9bc85c080c7135c26e800900d6053c26d84790216164418585c7021e314c4b3823d168d00be042810b0b2e1654017847f06061b34742402f810a00bc0318bcd011d018e00680850136018405e80ab001a021404d806100c603144c4893713a2270c2a382d902a60a947c88f8f1a2204f411d81af267903160e88f9080c722344e281d11f8a49dc7d2402f815601840178063001a021404d8061017b3e9c0e58989036a3f4a031c063017a267c0ce89d0817b02f44d7819d13bd02f62f089c3042202ce03589be80c729144e285e1146900be0558205010a00d40858591011e084c0e4802f0306136c621868105ee17141048160805f072408586cd010a00d403080ab021608140478213039205e410485910b82064c13c8063001e065401780fb060a02f400685970b2a1a0c35586a5185e36ac08580090b22059458d8ae30982125c983851d018a0b4c0598bee82f316442e080bd04be05e403580628393042c01a80ab040a02140478213001a026c2cb85910b2a0c0c187830d03920b0c35586a5261217040c986bd083638ec26e8e068393042c01a80ab040a02140478213017a0034030859500c609ac26d81c884d70c3418785910b82064c12f81788427136420f8164840b00d42cb85950a9651aa0bcc1d5138a35ec10891628157021401a8597001e00342ca857507820f1428186a10156374c20c8e3a8157136c26e865101f6525a031c9bf13f6020c49d4061806a042c2cb8595037e018403380630156136420f8212817b24f450b8083138502ae0308205015605e405e92e708b508f61c0906320ba40d48068cc5208d02f60df806100ce02ac05e8035021600342ca84dd02ca154c1e04179837e018405580bd00ce164403180350216165c2ca81790b82136c109c1650a96155410986ac82f306fc03080ab017a08142fc40ab82f206fc030826b037e01840318067010a00d40858591001a0ddc04d855302ca135c26d84dd047a02ac2e382a118a62e140a742a1801216441a7890912ea234c4b6897101a20cac142c1d1209108f600480670b220d3c0d68b57139a27244ea89e311b20cac06890372092392c82b802312c6506c297823d04e6270a135c063040a30a406341f583a23ef2030c085001a07d40e38093006a018426c800909ba00e42c8857f09b602ac2e3856704d609ec671825e84f7073c71b426b806a018426e84d9001200e405585670b22136c2e38e9f04be00d403084d90b22136c00484dd007202ac2e3857f19c507d601a806109b2002426e80390ade16442bf8b1b09b6135c26081bf009e02140fa820304cf19840ca41f5801200e40d685910b8e159c1338eb3064607d40bcc179127d099e2c885c703ca07ec97a825f897e160a0fac5910b8e159c00480391d1e003404988a31392275446c89631c6e07d4023879f24ad07964e489e30b56258a055c4d909b616440ca852f0b820c345fb407d83a23e92038c4cb1065018601a8071183a1644030810b015608cc163807d0b8902ae0388c1d010a003404a81dd1ba601840388c1d006a16442aa80ab03ca1702055c10b006a01c42aa816500c20b1c60e839f015600d42aa852f0b1207960bc930881570c540de406180e20b1c030807d840606f2030c17900fa01c41638c1d037e06b404280350b2e00242ca893f00c2) (q (ReplayFast.packedGroup 6 0x4c2c3c992e500a6512473a42859d6e483c8368107048a087c39f421584d60d9c219843b094e099c14a859b00d6109406e805304ae02ec10a801b00a600941108c3d188230ec14284cb0a1611643f9837e8177090405d428586ce11e498582850f2d0a5602990ec84d709ac120828380a643fa135c2670b36014c135828323f634dc8fe428384d6099c0298025050508562cd8053004a47cc8368c31043e1e5c23c8215050b05dc3c987f1276d0a0e2cd8283050a34dca2d906c850b32943bc8eb520d6114c2d04283850632948f8906b18e630c2141c327036a34d4a1c87ba84d7099c2cd805322da09ac7449173206e13c411185a084d7014c2cd9173004a45ac61884791aa240da133c053224109961b2858d00160da41e283090781093e06b8df8849751a42e0423d95d22b64581801d166108de0ea81d11f7508d627c8164844b156c232421b9dca06cc7d6420f883a16e42fa420983fa06420b4c18502d108160228ce881db055c07641c5819607120f8c261049507be0239358839b07340f741e7808e35f20f2c4e5080d076e1c3869a83b32cb456b41178a7e045a0e9c59b285d073606e943c80ef112403b41c98b3a0e0a0ddc55d039901be170806e835f17f49f9419d88ce0cba0c6c2ed09ed061e303856882f313845f9412d802e4c4a07ac2bd0c39036630287d2819f137c6b740c58cce17f42cd86270586503205fc41f0066517a041c9a1126a01fc04188a1074a262a05ed343002200e402593ee810b001c005809b012a021423793dc817709148d740b98cae1944a0c8bc30aae136c0b240a1883e030a042c00b10d64f7a030c17d280d016e0dc9360806b0cac289939506f100be2c88597006a00bc02d84d709b618b4697806080e7018c01c4061805e165c01a805b09b6164426b86270d8218b4030856f09b213740398989045a272446c810b001209e4a07830b12c6079401180be80e700bc2cb803500b6136c2c884d70c4e1b04316807304f208b2039c085006a016c26e80bd09b2136c260856f005e1824030810b001216442e3830b0172126c24e8af904ae079c05d8e9104be01cc498897f11a6259c16e826f0cca037c42d90a503623352039c05b017e079c01a84d909ba136c04280a1004601ca05fc47b1d1d028612b88d10142238205dc05b006a136c2c884d90b8e165c01784d70c5a15fc2e440b9806a016c26d859109b2171c04284dd017a00bc2cb84d70c4e0184260857f0c1217d4748825f017224c44af897f11a60b740f3826f0cca216c66a940b054a02ea05cc05b0afe15bc01a84db09b216442e380610bea002426e810b06162c6c05c8997019e235205cc1e9006a016c26d84d904be002426e856f02160c2c2c885c70afe2c6c03980bf036a2eda039c03500b6136c748808509ba02f401785970b22135c31384d9098218244a18a5f14c6239c16e85df04de1994534885b0d3233541528a2c80b700342ca805b078201cc01a810b001a16540964073806a042c006859501b2016c2b880f480b7016c03d80c50172018401a810b00120034119855302ca1054209840f00e600ec0ee8963131227344ef88a30ba2016414f405b818a02e401a810b00b608cc2a981650113164420985c50012105401d83eb03ba258c4ef89c90b52022202dc085006a003402d80f50aaa081409e809b05ca11fa09ec1dd1ba503d606280b9010a042c0048591001a059435e8417083600ec2e2809503a607744b1405b821600342ca80f50ae2081402d85f9060e0a52096c4191c762b9208ec1831611040670481b3036a3ba207acd6302c9031600680350216165406280d981b20592062c085018a02e400485910d7a106420b841b0b8a00ec0e98236818b07540e380b900c2021401a810b001e164400682330aa605941bb8413081e17140ec825f0aea03141f484b50c8a08d4a0540b9806a042c0068595017203662a58ae4817302e40e38085006a11e4085800f001a16540b283770aea2b9427681d503a221747df40c5838e0ddc004800d0b2a0f0420a841300e626bc4608a7500b2031205cc02f00c2021401a810b001e00342ca80b90aea2b94281816501b2061c4ef40d9821605941bb800d0b2a2b944c480090b2217b406c89d104661d5c20a83e9069e27344518073096a174402c8959031903662f6810b02ca24dc004800d0b2a0f8c1e0841708360d94451808f096a12dc4ac80dd032a006c01c8af516d61cb44e1875d08b902e6042810b001a07740fe80ab03b60b941028165017208a404a40bd82a6055c468407780ee2ff43058a0681771a644b440a185060dbc06f87e511f6239c1228241014101de3088bfc80b707c415e8204805f016c186810b0d9a016c1828035005e0c34693811c80b700d40178d2700b60c1c1878295005e00d4693805b02160c3c2cb85951e25016e02d810b0b2a165c017816105c63c4a037c549027d016e017805b006a2cf4085800d0b2a0c0c1288253096203d424f84ab02ca01bc1648471029e01dc1e08233082a104c05d406f805e0c0c129803504a212c4085849f02ca12ac07a805b167a0994238814f00de01de20d8417083202ea037c02f04a600d412884b10216127c0b280f500b62cf4006859507823a7411984150175016e01a85970b2a4f3c138865d0eb208bc32682c30d4900be0308009001a) (ReplayFast.packedGroup 6 0xd3a211c323064a06fc5ca911d22664c3c33d912d136a196c89843df87be09a419280a287bf09a419290ef005e4ffc01285cb0c060c8c193832507be484c8f681b5261e48442f7806b140a40544c743df864a1abc0df8b9500d6263a028c0510d9909a62e582690bfe0c8c1928423004a167c1ef8505030e1884355837f2239108e2e585ff005e1662134c02f07be09a43578283804a494a134c3df0bfe00bc2e585050d4609a430c843c84d30f7c2e58505080e17fc35186bf0d5a1824191832507c2105c20d84191bea002c02681870c46186c88e84a9046e077414188a513c2236c4e089cb13ca007c13444079666067440c857c88070c94193912a87bf00bc19183271b1a447a064cdd901924f7418393c887bb0c8c193911e879700bc62843ad87ae2ef2167c17f059d0e9e368805907250e96191832508060de21c9c32322490e0e05289c680b3168c32d867b15a1015602c805500ae267202cc91d00b224321bfc4a71cd10dbe2a5855307790cf651988af00ae245a198c04d10990cbe1918187014a0b4c4a04311828e059217fcaa701a6034450793b1125d0bde480868512090b9e191832707861f647ed81d5117d0b8e69185210fb10b8624e81648583380416083668593382c62c82c9030a46aa16ed2c11026067c653423589fe08d2169d12905a30a4488642cb808e3e3a164c17d18b10b160db81b51e350b061c7816480bb485c160922b058a4804361805c858b0c8c8de81b30f650b068de81b304930114677876d249231b202ececf246206cc02282c50f1a1e1493c8827247a059c9158177049201742ec92010bda36cc1604249858a1e1493c923d24561e1c39383cb240209247fb809f03aa1fa41f183e50d52485a124c3cb24020b143c6804504910b160d9804518da46f2124c249058339fc90b42b1843e1902157c1d124761a4a124c3f106ca1aa4918836b071648ac1248ece80bb1e343c287250f7a49e402e83310042059a134c2690fa10aae2b686cb0a064afa0f1d18f03c64642150c0250b1e1634150829f0aca1112150c0250b1e312214fd30509be059214dc1b50e050a5622a8846850f0c8c7294285802e0f741a642839b4e4ef2135c4dd1c75099626d841b1c75088e0338c36841309cc1044215804a001c00583d9255604b410a8137176234b41c283f107de50740b24215804a0c441dc87da8233009400592ab025a01a498284df01770fcc0b2402981ae43b2012c0bb0b3a00a4879802504ca0f8c95e826b0052046489d8327042a0a6c7d3411984d600a47ee8327004a0a1410a80290176167c40a882f0232088c2f792bd04ca3ecc1f18e0e82330a1410a802905060c9c0128215005202ec2cf9159257a099408c8fb285070c9c93e9269042e0a1c40f929908a64abc14a861705061ac48cb426b84d600a4875429b973e453a012c029004a43ba14ac3270b1e088c2298c7726c64dc2135c029004a09ac877428580524072135c215005202ec2cf859d257a099413583e3050a367412087770ef640f48c6926924b90a1601490e884d700a47c74215a1ea00a610a80250052443a10ac029042a4452133c3d90699085601480bb0b3a444c0da8029257a09941f181e71f25014e02982151802184460942158c1e1834601405397a22f3c3058bc6805b1db4924863e805309ac133802d042a00a41108053004a06d463483271bb909ae133802d00a609941f181d10bd1099e0168215044202ec2cf859d004a099c89690291dea114c035826b26e211e41b38deb067a06545d2817d1cf509ae05d859d20521f8c0294267842a4e2402942158176167c2ce9143005a02ec2cf817f042a0c9c40d80bb0b3e40b210acf7101d640b208cc3e3173d014e05d859f04d6014c8e180bb0b3e009490f859d24664af49488ffe80a7014c10a802d02fe046411c824304ce40aa141c58f0b1a1c8421642678442163c2298c5b0ee21dbc951881f26e21854150914880a702ec2ce802d2282099c05d859f0b3a014c141426b8176167c2ce8053064e00b41358283a4663754065908501d6438a135c327042a099e0148df8842b02ec2ce914082d32fac090ccbf06c900b605d859f0242414c110859d209e4144012904b00d60854409927902d2391c1c5836507c636ec0ea8641005a3d9c77781771015048605d859f00d6441c05d859d220a087c090928d042b02ec2ce8265197e17bc5024121843e02ec2ce80250b1a002c8da91b3042a17bc40e8a050bea0f4c0904215804a30248da40bb84d60a6c1558267042a0a7c14a80531e620a1414180ba850b014c84b42838eee43fa133c267050a18249614267842a014c798421580a643fc14f829503ae085414d80531952425c892859b04ce0aac2f4421585060854229829f052a075c14d832700a6163c9228b5f103a32b423c92b106d24a3c1f182390bd61b3c31d8657224d0aae1f18264854b356484942a188f24d7a14fd2bd0537014c012911c852b014c7ca4285817609ae029910c842b014c8114119a5064c2a05dc053004a4474029826b04ce0a5405d83930b1e16d4007858d0b6e08541c780dd0232166c035859b00a60a0c1428eb720da041c0be8b10850b014c1108e3902fa39d210ac2390482091465791ae817709ac0298367094e02ec133826b052a014c2cd836708f2129c10a82852046))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc1d684a50aae155429a83d31c760f5c06080a1064a1b140fc94c105360ba403d8477152e257448283ff08b20f9c6f287e114561c6406f845c88ef0c942ef85dd08e2274c4a488ed21ae379406f8a1885d3028421d802d018204dc1e98e3b075a15540fc855707b20c941748a970bbe11c44e992211fda0f442e7808285d310ec01680c1064a11641e88b9505d111c634285dd150d0a6e56a85dd152507e6050843b026e0f5c362802d075a15541e98e3b07b20f1c0608001064a519c5458ab5158e2b2c34292211e9a06dc2f181a6826f10ec0fc829b077e00141a7802d0876029c09b80c1065911b619280551e9217bc7a344598bba1162196c325037e2e54101429b887607e401680c1064a10c411a92ab069606fc5ca828f883a080e4d082e9136107e621d802d01820284192858d0b3e167403483bd0782347424481bf172a10c411a8005133a26944dc89b5069a182c20e921f032f17344d840c18182128424a83ad07d20d845a28235025103069b284a1092a0eb45a28235024501765ad8235077900b621d8403005a01660258215002e0304008402d81420c9c192802d1eaa01748c5402d837e0c9c0848059080610ec145828f005a0c9c236884513620a6c2f7913882af074427d4109840606dc0cb402d805a10eca608403064e11b400a8323064a26c446b86ef05d2055c4d083f106c2362c4cc88a10816007c26981f91cca0dec72781090f9e4d7214dc327226d0166193817701420164918829b23150ba605085dd0bc226f40e4d433131501660bb8001064e072414d82e902ee0a6c238805909da100c21d832300020c9c0d4878b10c61a3c196847726ca2b8a23bc403005a10ec1939369037e428c74694c12076041c46b4471864e100c0bb800107e206fc0e4829b1e3e3eb40db81d5132a262c172942a83933d445d6918680b30c9c201843b00b20efc1e6804d06ca1aa41b5913902ee00040e481b703521e1c38e881126ea0c9c7f78c831d8d07261938f0c80b30c9c201843b02ee02841eb83d3047e519c43280bf00b20724101829b05d306dc78f42039ea206cc8c341c9936226f42ee89a0817f291c51b85dd14a501661018c9e805b0c94193912b005a10ec1f886a9079a0652016c059064a0c9c8bc8059064a0c9c05f8f451fca484c0bb8da1037200b205fc43b0182005c1ec804b00b202846328025025a02fc0e48aed0aa60efa0e4c12d002e0f640259499077e10441fb40c187b2012c2ca859102160f04119812c80b3028421d849d096612bc1d6846d0392219402c80c1064e11b423b86d109010306193846d1fea0ba4449847b1ea611c40608ecc88e311c453b4481864e48ac2f7889314ee11ec7aa848108e300541c583cd1be6362c9c5852b08e2230a240c3271eaa3fdc76780c18182027c4614477a45e1b449184059864e11b444a8a81159611dc7f8922500b2167c5d88ec908f603047a8809f119911ee10a801718c90166193922f00b248b20e4c4b3196a072498c44778ba217344de8ad504060b1c3638dbf0d950a6e000829a84d30c8c1928268887710ec239c323064a447221dc43b06460c9c253911e88e3015c493443b887611be1919126887710ec0508323225111b610580a726f20d9222cc5e113d910ee05088650875114e0268dd904260d9221dc0a106460b4c05286d114a510ce19183c30a5a0b4c0528a53149e1a1452144239596178454b44018da227b21b7c305032109a614891c684cf089c9944249839e4aea10dc21b158629942d489808437086c4b785a512f9086e2d585a714c1079e4d889b50b4e2582050c28304d2172c0f380a10c0e12842538505017b3744734938e8143079c14185cb04d20f745ad824905c617d411f8b23084602f438081650a6a152c2a9855706de0284257884281431bb419383250716028419b821b08662a7c4618ab51516254c26681590a16100403f88070fbe0f9a05ec28303ce0f74591842316b608fc134824905c600bc26c84d709ba0f7c05e843b002e099a21dc5f5064e030c10d843314c223e4461801f1d9a196c765421b864e489c7f78f4f1d8e027c10d40bd802a02f2219c2e90bde196c916442384d20a0c0f383dd04922d6c17185f51586108c0b285530aaa2a3c2ee8ad088470a0c1ee8b5b04d2079c12482e30bea2b0c01784d909ae137424e83df0fae23f4193842321b20c9c008907b002a041c76344238bde436c008907d002a041c764423f895a08fa174d22f0bde48a2171c3890b3a092a124cb5b09b605942a984ad0d5233ca10dc8b90c1e182c45493a51191079e14181e70b1e181c1ee84fd0af2172c1eb848f077a00141b0872283cf0a0c2bb87010b960b8c27e8327005e108c35186ab06fe0ba429383bd07c60f7498781e71f7e3fbc10d8ee504923eb20f3d139057e079c89b42e98b960a0c27e84230d460c9c355856d05d24c241bf82e304d20c8c21983d723fa0c9c1918fdb03ba07544eb89e50c1627a2219c2830b9613f421186a3064e1aac1bf8323091e0ef41b087d7223d108e14185770e02172c17184fd064e0c8c298852d0a52123c1de843d07c60d843eb91fb1fb63cf40db81d50c7e1e1c39387e9037e01521cbc39702c90a0e141840287bf001c0128350850700bc141860707be09a401785cb030e1abc26b8422885b0eb423189dd0ce2) (q (ReplayFast.packedGroup 6 0x1a2c4f48d01149d054619184a7224d00060c283270646057401f86cf0106008c05080010bda080c0d392010da247fc24d87071c76054414d41a7807e00042ee85df13a6020c191815d0bda080c01180a1094212541ac8d0105a628da000c03f010600042f189a127762a2a000c083017e0f1c00081a6830b0574207841706c90576011847282a31a142388ab4826f10649dd8e3b02ca26b42968685137100fe011803f026e0c8c192832723da02848fb8865095643148e391db234d04de2aa80a10106008c19183271b7234a44328303060e126c2538359235207040e8898a807f020c4de803f27762b2a01fc0a100460c8c192803f23ee020c4de870715aa04dc55f8689017e1ac48f985ed000206a43c3884902a217bc8f7415180460c8c192802d08f2175c2cd91f526da18f209bc0a1010626f43838ad5017e008c1918325007e47dc35986b1064e47b40168987075e0c242188a9714d62a9c1ff85a909960de43f98456807f1e2409b80a1010626f43838ad50dd600b44c380bf00460c8c19383250fb22afc111850f119a0564206815106c20ecc5358b01004216a4553837d09961f34318880d100e115c29e86b112ba3ae46f8803e82a31f6419183c500960f4411b89ec826f028404189bd07620ed454b8abf0a72116455f870715aa1cd40fd892f037e013c0938a53057206f2093c2b50a1e112c0a88126817f020c01180a106460c9c192920d23e247ec25084a7092a219490583590da226f438393bb15aa2b2c05f83b1076a2a5c55f84590d12340452940bf86460284011920d064e0c948f891fb094e482c3688865010626f49dd8acb005a261c250849506b202fc00d813714d60d846da8a9707a2116209bc323064a16a46478409107e1e941be40bf81060c9c1918023064a47c405091fb094e2194906920b0da226f40168987094212541ac8f411d6a0574466809f00423f7c6da8a6a81070c9c1918023026e06d48b6808300460c8c09b84a1017d04de19383230106008c8fd84a1092a0d647a081b322e102fe24a83590589020e0118323064a47c40da916a80470c941ec83d3004602fc1c48b9507a6008c05f838901420c9489a83d3004602fc1c48001064a020c415870f03520a44887408387a6008c05f8389078e020c09b8169864a44ba09bc3250bb61ac4898408387a6008c26c83ad026e0cdc184855707ae08cc05f8389073a0ce41ec83c7064a5214042832d0bda19642ec80831fcd04de1e98023017e0e2420140bf864e0c9405f912b00460f5c26c83ad07b202fc19b8339067600b405084a3026e2ed436285f500d60c940df8b9500a6079c90d41378c024c745f6830d05864a7a05fc0c10bea008c26c83ad0aaa0d8419380a1014a2ca405f402380460d0c1a2872306ca0f64011852709ae05942aa8ae301420c9c1928137242e484c7a281b7037e26b44de86850d1626e44ca82bd0d9504de2aa8527014215f43628055864a06fc5ca89ad137226f43429134804704dc1e3802d01420f641eb8169018206140fc823504d6136c10d83510256167c02a8022843705a409b81f9046a136c1ef854b0d3a09ac21c83d907ae061406083c7005a02841a3812b00461c1c98e805480470c945ca8325134225844d28999136a235c48683fd04da16ac01180d10fa907e61ef84450b26163c1e2800506a106161ef92e1000a099c11a8ae50b2611120b4c13702d21aa4201416987b204dc1e3802d06460c9c1928169075a38ec29a81bf06ca37846ef917924222e544d08961135a26944cc81850a160ff4265939506f505a60168327064a136c1b29213055645e209bc02d064e0c942a98137075a136c0fc917905c605a410d918483f3154c1d684db03f213741eb83d9078e00b4050832704ce0aac11f849d105205a4432821b24563b1c91490d90da241ec083890485570c9c1928f45242206e410d85ed19c638cc4cc85ab1369099e26d802d0b5907e60168327064a484c17181690436489209bc3d70aa6059424a84dd09b60f7c1e3802d01420c941ec83b1075e101c22285ad0b1e2c6c00a806b00aa2e544b0899911ae263c0118b5880ab0c940d68ce30436487490c9073243645ec3588266805b028421d802d018204dc2a981f9050a01541ec83d707620ebc1d68233080e136c26e83df0d8a11142c78b1b002a01aca5b8325037e2e5402989991142235c00f8ec080ab10ec01681370aa607e4142805509b208cc11a8146850b135c5954055887607e409b8553005a0304050832507be0d34094834b1be61a7400b84f90b3e1674a5b8cf3025634740df8b951372269445089b50c1601547a541f9826e10ec01680c10af2104420a840f082607e413bc34b050a16740958325037e2e54450846d136107e621d8137081e1044209841507d615e40fc802d01820284192846708622c04362858d025a0d3c0df8b95002a26e44ce88a1136217347a48ebf013e3f9a0fcc1370aa610ec01680c101420c94025804d16660eec1d98d8b028e08cc3628129037e2e5426b89b9133a22840b2812b00aa104c0cb8f48826f10ec01681370afe09dc2c68069018207e213bc02d087604dc2bf80c104ee07e6a33832c826f00b421d80a1026e0f4c71d83ad094615540fc859f08ce18042be8407014a0ba4155830d0586500c47442e9a5b64c720fcc02d0876) (ReplayFast.packedGroup 6 0x8c192806b014627cc4e082e503be0a5a08cc1c1064a0322083c59f08ce21dc119834a814f000408c80a70b9e174c53b40a7800229f42e88ac680a7273c4f485cd13c1008e01180a702d101461a6835308220a82011c023032e01ac053810700a600041928147014601420cbc107014e008c000859f08ce07641a54051800201420a8c395069501464fc8a050b9a17440288a0a81770fac05d4119800226e40cb899c820f029c20140c382324a22053c02300a60004193805d020e016406183f1079a029c9b28e050243042410140c38046000402e80c2820f50d4061c32702ad029e0e383271a06055a029c02300a600b40538deb26460652053c0010046014c05381d3041600b4193832502a2030c2fb81e7078616745c184130a9a0d2c23e8191062e04dc1398279242a3aec8bc907101fe089c867810711bd014e011800100a6001400b80150dea06a419f81f5024207ec0a38207046613fc09241fb864e0c940fd4207804606a420e8001028e05941cc8bea83eb008c0fa81a980460c9c0d4836507e20d9c06081568353008c0298015002e1bd400281a926f204860e381208353008c00081a90b3a0d2c0298015002e001c18a82070be6088c233846308be04dc0b2866b0cfa092a0d4c02300a6005400b86f5000a071c65f8121812e07540d44053804600041928053069e16342ce8cbf0242030c1e0412180460004029834f0b3a0482029c02300a607d61c48bea80a7000401181f9083a0c9406180530435030e02681d503e9014e2b68023000207e420e832517d619642fc8b83060e0c3c9fd80c3044610d40e082990d962e540294223864e0c948d892131e8a3aec8bc81b902fa258210dc4df00460c9c192816508c607ee0e891b083f30d4c2ce8bea83cf082c05383c1000a17dc2ce834e82a3008c00080a704160c942c685f9025a4de42fb83f908422e540df85a30b7626d4450899d135226844cc84d1010214fc1f381510749008e011847282bf108404b40238046071c0008323046e013469183f1286a16341b28097005a2fac10685b90719008e0f385df0bc6224c545802307e207e421d815f24a604e2011c1e70bbe0c8c193832523da07048fb82690045079e19181e7046d07e6191832703aa3f6a0f3c00106460c940f381fb06460c942e581f907e250d4432842283f70c8c19381fb286a129c0e891a883f70c8c19281f983a2469a0f3cd232239057e012815e83b70fc4a1a931f08a5076600081470b3e21dc0ce92ab09b208cc11a841d0659074e0038025069d07060008283037b2e9c00587aa828f13e40a3405d80ba117c1c383df187e0d2a02ec1bd16b6017411a83ef062106f6060858d0b264e1c22f846306ce0e1428840998a4e0a02015c02b0131012619183251fb23f8c1b186df08023f82000c04906460c94000911c830b106c7b941518f9e1f7209cc32305a6008e0528a468003008c0008368826f117c11a40498002008c1b480010046100c1eb83d9026e04e4024815d014a1b140df80528193443c148913480a70c944d6899513721a2489a40498002008c20183d707b204ac09b813907a60edc27f823508be029402480cb07be13941cd84e701922cdc0df89a9134a24344ca88d7136a24d4068826f0a1101260118001080604e41e9823508be0f5c1ec812b026e51fc68e8049014a0c940df806b132a076409a907880930c9427481bf00d6014c024898e826f0c941ec8b94807f110421f800b0b260f12011c023064e0c948958001075e05441d9803f08820d1409b403f8046100c012800f02a200fc2ac856d00460ec41d7800102ba061421b859883530c947cb4185813210fc3628605064a44cc1929135225e0d04898415d88ce180421f403f807e05460118472826f313422340c3864a00445ca81bf110902fe0458038807f008c1ec8001075e0f5c1d6803f0046100a01fc03f08be0e6c33c84e70732110404c843f0196181430086c5064a1b7c0619135064a054405f86d11d86041c83b40c3864a04dc568907720ea196c83940bf864e0c9486a917f0da204da011c3af00020fbc0618023053a00fc1d6402387620ebc1d980c3038a0004011868307de0c8c05f815d0aee069c0c28f6d2191069e3028dff239506162bb82c10d061b7c94283231d66481c368836709ce2414083906882bb0ec41d783b30186008c34183ef081e00040b28527087e181436f843282a30bdc47a40bf881e00042d180bf197a0ebc0618023081e00042bb868307e20fbc0f287e7087e181430086df08de1b441c9865b15a104de17f8904817f02fc1f88323046d02fe1d780c30002008c1f783c706ce033c1c8843f0c0a180434186df064602fc1d3920a8187008c1f883ef064e0c8c1d78001078e0d9c14e8fdb03aa030c6d680bf23f5030e193832307de00041b3829d07660ec41f88fdb03aa008c34183af081e30c416091d307b614b479e80c3013e0b9c45288c91a521a1446640bf8d060f8c2d18b8d0bde32fc4168ab513c2209c69485d50d0a2b2a041c01503b5008e000802307de0a741b3403f88be0f7c2204023864600041ee9129005e1be49294001864602840119129004602fc0ae83270646061400083ef075e0d8401f80830da205448ff849b047e04dc18d852d034e1a143588ab523fa17bc0e991f8834f26e45638abb0bbe))) (q (ReplayFast.packedGroup 6 0x165c00780090b2211e42a585070862006416880b707c60ebc11981250452059408b94b9092a126426d80c904ae01cc8898bf906e212fc5348a1314c605c431b91a480e700242c885c700e602aa05bc02f014200342ca83c106120d9406483c7006a165c085854b0a0e003c2c880090862006416884791782042c050854b00ae01940178591001a16541e08309016e059426d83c7222617042e385ed02ee07fc66840b7805e00342ca83c107aa106463881bf19a206e415d406580ae028401a802f0216165c00780090b2200342ca854f0a0e0464218801905a204a41e0830906ca03240328301022e125c322810916fa0dc48894065806a165c050810b005e153c283800f0b22002408c843100320b44094800d0b2a0f041848365019227241b981bb0fde27541458f93011e106c05b826500ca09ac4f1890f01de2362094c10b005e153c2838431075e35341198125939a275419589c882330004050810b005e153c28380350b2e003c0048591001a1654221851f019204841e083e31a9a0464091834f13920b441b8911321fa0494a5c816508260db440a412593b2003c15180fd2119048e006859508220a7a090c02f0142042c283800f0b2e110c28f80c900ae0ebc067812106b204246688c71037e06e46754121805e028400785970886147c064846100d601549fa4109805e0d646688c71037e4f1a05ac9d113b20d5c4e440a1805e029405a8a4100ae165400683c3078a00d408580a713561c1c55c868701422af205ac02f014a00d42ca800d07860f1405a81091a9a29443428a4d0e0e264c87581b52229046617a8c56821302d401780a5138a03d60e890fc816b165400683c3078a00d408580570d161a2405380b501432bac2ac80a0816b00bc56987071375029e01781b519a1028605080a30b2a00341e2802f0b2e00242c886df18ae472c181830505de0bd427284e10cd213a4117835100aa02ca050c00d0b2a37d401a802f014a042c053910f034208fc05040a78002165400683c508f20f8c92840a38b2e003c00685950b7a111a050c865039607744f589db0d16271203fc02f014a29345338357019101d651a8a950d0e2a42038c10b001216441a8835309b2357202ac057006a015409a4057805e200a02ac227222d014e035802f014a032405189f080a3165c00794b90932012623280fc806b00bc88d402d86ea361c616402380021c2a010c59f08d24aaa000c021064a0c9c8958001004650d41f8804d077e0d942a584d9005a354c04b82f1006a01240b28525127e01d2024c023286a00841f88365009a02848a34035804650d4050804d07e20d94010914700460fc4026802d012e50d4193802127da06fc090402d80460fc41b28021083e00b41ee83cd1c0a4f7401a402d804650d419383230042016488f402383ba008c01081bf0069008e01181dd110e11ec016403580460c9c084898a805b0c9c191911f004300040288021006a00b405081bc806b50d41f8804d08620efa016c00100a201740ee802306460b4c1c1402180a2008427f84f903b60774028800100ba10f401084f909fe076c016805307724c7c01a81490046273c4e9893913d2174c2e6898b13c24ee4210841d114a01fc024405380460c8c07a8cb703be0b4c4e3402d8002008427c805109fe076c21e805d004600b41e0804b006a01540298cb703be0b1c4e7898b0ba22782029c0230002029c1e8805280ab014401084f909fe00b41b4849502ca10741b240358646448a016c00100a210f402e832305a6000421e802109fe014427c83e9046a12540d386df03b6017424a84c10046000419380a51476271c5198a3f14a6144c9f585410dd225047b781e506ce054c5fc8a4b09ce04e431a88e5080a03849524021800210f4028805d00460c8c19282d3014a28ec4e38a33006a348c1de83c315e60fbc6a6800b192a4fac5298441115e0cbc3748549005a0d844b58a2f004201c201ac00100a20c8c02e843d05a602945198023138e28ec192859300aa10fc1f88d4d235a00b41b08c8914a604e44b58a2f12821ba42a48405099616a40a9803480a30c8c192805122390156222800b077d014602a80511082014402a8001024613fc0a381c100460c940df8b951316268469489bd00ae0f04002834d03f217744d84057800216342c9938706961364147816480a301540e08001064a11cc0a3805700a244d202bc125046604a2028c1c10002015423980b500ae045c3aa8147020e1b14011832509fe08d41dd83f70982014400b812b037e2e544c5899d121a26e44de91ad011a1bac36980a7079e228208bc60519e21a7205ac0250ae6380a02bc05506460c9488e84150822104c2bc800104ed01560e08001064a11cc23184670d8a015409b80b50776104c20a8117025606fc5ca80a7133a243445080571e91045e00b8aec816b11cc02a8137000204640268117002e02d4576411788e6015409b811900f60fe421881c108c6119c362812b022e107420f8168822f000419281bf172a26644ce890d134226a44dc84c5022e14640aa853f0dd64caa0b4c001064a03240528a33149e0cf452385cd1e910466239846703820c94064816880ab0704239800102320efc6c283bd0016164c223846308ce1b140118325037e2e540e4805482330464239846308be02ec0e0846702d3) (q (ReplayFast.packedGroup 6 0x16546fa84ed010e442c091878f2211021e0008047039e021a09ac1dd000201941f18019005e042c2cb800f0012164409580470356048c1488129126e04d4a5c8081014605941d7841308220fa41a789c901920b4c1b8914506da1bf209ac00100320a340178803024600342ca808f02320f0c05389db131214f438389e70896200438c92f1027504ae00c802f014a3e8c7c88291056504a614881cf1f45048e00c802f26fd04662a680e4811f00bc085800d0b2a15c42838df48103165c0078c4880cb023c006859507820f14040806501ca0f540df82bf133d01960408595001a0f140328019005e13fc2a785510a962a544a38369150a03240ee89d102ae02d624284831a9d02062ca800d078a0f04032808f005e165c040826b01ca0da427f854f0aa20324069827503ba374c05a8beb0b72193c129830726f502d609585e30169034e00c8597001e195c081810901a600bc2428b288103165400683c100ca00bc1ea8419082e0d9406481dd010206fc4c483e5020102060df83e50bc204044d74065811e00bc052800d0b2a28d41e083c503ba271408c812301ca0f540408064824700bc0528a35001a16541e281dd0a9e0c82072c02f0216165c007850729720592040c1ad06d200342ca83c107aa106c20b808101c9046613583d5083606fc4568993010302040804117805e003c65d80fd0e2603ea084c019005e03d6148909a819f0a8c4ec40a198222e22047c019005e042c2cb800f001a16541e280a10a0e4fa42a7855106d203f40478657019e08ac069c1cd1439033e047802f001a165405093e9001e0f1408585070aa203f400c80cf01a5023e047802f001a165405093e9001e0f1408585070aa203f42a7859704ae30443278b89026a374a069c02f001a16549f4836903ba00bc05281d113a2271406483e51ef1023e017800d0b2a02841e2810b0a0e153c09e800d0b2a0f14085802f0142141c2b89467011d033e5ec824104ba2ce2047c02f001a165405083c50216141c2a783c1001200f404783a9030a374a047c009007a00bc006859501424fa400783c50216141c2a880fd0a9e16442b380cf0b8e17140c18369005e02942cb8e2b1ce2023c0ef8b0b0cae20e450880b70191033e017800d0b2a02841e2810b0a0e165400683c50a9e15c42fa813c8143165400683c5078200bc052810b0012164427f80a102ca0eb412a841908360d9401c80cf0b8a159c069864305a60b244b440d3805e029451681091afd033e0048039005e16440ca86950b82060c0c883070dc6374a050c595001a0f140178597001e164405084610886136c3168627058632da050cd1706ca00bc2ca800d078a13fc0288053019215fc00c8597001e002403580a108864fd42708211016e095c608864f05de0944139803d1c0e159c5ac40b79a3e285a050c06b0b2a00341e284ff00a215fc0178431092e02840a78dcb06060c3c0ef86e10d710286000825700d600bc00c838113de40746ad873c80a7345c1b28595001a0f1400c802f014a003c0048a2d294228d4050806b00a627c41ab8a3d0862125c51c825701a60e0450840a18afe006401780a50b2e003c2c884610886045c51c84db04ae189c5088b5d070201fe0688914803303d400c4075801a2eca02ac009001a1da401c836e806b0034183820d0ed10066050802f014a00342ca803500aa152c00c83c100ea136c1ac80ce80eb00d401780a501420154006859500320f041848a2d0a96292403a8e3b06b210645be81bf148a264c2d280b722c501d60508055021600bc2a58507014a00d44e2849709320c0412b8a51142218dc88c4019805e029401a80a100aa042c2a58507086228e42cb800f0b22002400c8479138a0f8c1d78d4d046608a45188a51145a059408b832b092a136c8cc91c7239e1f0c5244055805e029401a89c50142042c2cb800f00aa01d42a682290a0e52ec0b24075805e029401a807514a2028402a82d5001a16541e08a3500fe105c08c83a30b7204862ee8a4482330f64067c1bf132602dc9be9164816f06d40d98f3680ff00d401780a5146a28f4050805505aa28b41ab910e80eb028402a82d5005e029401a8a3d138a042c2cb800f001a16542a78d4d0a0e0f0451a8443019e1384516835906ae2e54032c1bf1325015601780a5006a271405080550a9e34a202ac02f014a00d451e85970c9e07cc88c40358142165c006859500ca02dc02a83c10242154408c80350c9e343c12b8199223100d60068595078204842b880a1006a00bc08581830252080409a80750bea34743658c6f0cce0c0c129812280eb0da401780a500fe01d209ac5b90bf501fe01780c902561a1c03f8ab082572acc1ab8a68825302840068595078204842a884ff0ae20da401a802f0b2e077423f809506060baca4393730cae048c66881290d0e2b242e789ba8253003c0818ab1144e08ac0cd91188247060c05080350216003c13e81790be2053c09a4119805e02dc02a8369019201944e880b50232083c7534055816e01940508035005e042c2cb800f0a9a141c221805513d61a1c4f381190c36347208cc0b713b201942cb864f03ee446202ac035005e02841d785910012153400785970216141c2218123069e0b4428f80c904520594a5c84e108c201cc035805522260dc44fa40b780ca028401a802f0216) (ReplayFast.packedGroup 6 0x62056c02f014a018c5088019001e0414047c0ff039901ce029802f014a018c51e80510032003c004800d00e6024404582ed00de27144568c5701e207ac52894a10dd20b7c047825328b2060c1388969006e29240f989f1003a2d2c10e8e92811f00bc0528063147a0024006800f00e601bc07894a10992014404889c505da315c52882df0a82022c45681eb0ab6014c03d810b0b2e18cc8e58679145a102c00f80ad0e5a03b443a87f50daa124421284ef0a0e2902039c02f00c601440858597001e01cc03f91cb0306094407e84e9017501fe00792f704ad01ce01780a500c628f4007800d0012526c2a1805300a201ec2cb8591059a0c0c182830705de0bac09f89c506ee024c3ae807304ae03f408c84b9088e25a403f84e309ce13a408983670b8e2fa408d407f80a2042c05d407394a21ba40a9802f0216165c8e585df148a37b406a81af12d208bc36481e913e23384a46406f84ae165c29b82ed0c9e060c1284065801a01cc04d4053805e029400c806504822844028810b001a1654029806f078a141c2a8807500e70bac23f406f81ba00bc052801900ca0904508825700c6014408585970176472c0c184e904a20bb4070405381ba00bc052801900ca0904508825700c601440858597001e110c02980bb09c2472a029c00f0b2e111c27f8051021600342ca805280cb037401780a500c628f4028810b0b2e003c006859500ca01bc223807300a70f046ec841b02ca0394029407380c6003c2cb80dd00de110c01780a5147a01440858009001a02eca5c84e12942472c0718257142101be0288063005e029451e8065001216540d0810b0b2e1644006822b0a0e023c1e281652396138433484e514720d4482640658b2a06842cb800d07e60f1427f85510a9e01d4115847f05d6195a031c063001a152c2b7859502162b92031c02f014a01944e2810b1a522944031816500de28d40398421024101ce01780a500de28d403289c51a522944028800d1bb202540a08071856e0482037c10b00c602ec0284063805e029403289c51a52294400c800f0012003426084dd09b61364a508a49145a09bc0378a1105b601c403f806309e601cc456803929362fe400f819501be097c0578e5c80ff00bc0528009001a003c26e94a100ca27146948a5100de284416d80710b2e136c3288053292d01be01780a500ca27141758795017211fa032c05100f600bc052810b001e00240068595038e0194389879514a2026c049949b0142154c26084dd09ae136ca508a39149209bc05c8303019e095c06e849900de141c3b083c30e92521c03f810c819f019402881c7001a1e5404d80a101720c14181802f014a002400784dd2942136c524826f09ae28e4a4d81530aa61c4c52882df0dd2024c0858595092e141c1e18a41290e396c2858915132608b40688d670c9502e626d84dd0aa6042c11980090172095c128827104e60c2c08740b989b6135c26e8553021608cc028802f014a00242c88d31093e1264129945904e20c2c4b485c7023501960e38051005e0294085806511c613740508557019e0592050c10b001a026c1bb855302c9019601780a514220b5c0e380510216003c082806501f636dc0a08db914a201c405c816480e3037400c802f014a130424e849f09ae136c26c8071149228b431b80a12266449c130837306e202ba050c1f1235e0dcc8db4065805e029450880190216003c004800d00ca037ca4d85570142033c0b284970399033e0e38051017300342ca833107d6106c04b40a18a6e01442cb8595034202e425d406580320744032909d0032087c8054065800249b2028c02f014a003c004800d01e601440678743022e5284a4d80651422037c0ee812680cb045c01780a500a202844e2825700ca042c0678233145a154c0048591001a165412683c3069e28c42838431046e0cac51c4117819e11e4028806507c60064017810b0212045c0918241192e03241f4823f03ba1cda067c05101e6019408e855b03ba04a406781088253019408e81dd0ab60144079802f014a0384093c9c503aa0fea08ec0f3005e02940078465023a038400080511ef2330c845411d801e03cc2328051021201dc05080cf819e045e00c802f025103e60178b2881c3003c004800d01c25282059c10b0b2e00242c886a70ca6060c33c866d0cd20d4422d806b0a6602ca03bcbd904ba23c2028c0f300ca003c09580650216154c02883e905c1014607980650aa600240858051061608cc23c83e30b2201dc20a8413011e159c2e284ab023a097c74f8ebd04f62bdc64b40779a1a0192028c0650aa603cc00780f901f6053418383050606042c11981dd022e037400c802f014a165c00485910322064c01c85a3082a31740b2822d260e013c02884d709b618b40a785070b821b2418c8bf7052607b429d8bfd00ee2fec093892081f30194085823308f203cc1f1800901f215fc20a841307d2023c01c84ab026e09cc0c8830728b104de0048039047216442e2856727e2097c74f8ebd04f6325a07cc0650aa6042c07c8164826b0d7c0b9412b844a03f2070ca3d01c2526a094c129024503ce09a8cbb0b2e01942ad814901e6063432b800f10424fac099810b0012164400685950256011c09b811902ca0f0c27184e70b62044c1e383512266449c8018e80826f011c1f1802f001a)))) (q (q (ReplayFast.packedGroup 6 0x27bc26a821f004e018c088818f00661d2c03388ab0e2a2bd42d74027803602bc00c805300d600d40fe806f00aa36dc0848241038e05bc3be871f06d60144013809d1b91006e02b805300d600d40fe806f00aa36dc08480af003209040e3816f0ef649a423a877511c20dac01781910326006c0e1839d0b7e03241698a250c4a2c5c6b984c7109501be13f8bf080d701ac02a803508fe0adc2ae8d8880d725cc02a8035015e014c028807b00320c0c182830705d605141798967126236241088241048608ec22e85fb12ca1d842d185b9045e4bac4bf86090cbd015e02b805280cf014c00c802f0522451200ec009006e018c2b38053005e042c26f8d17098603e4283842712f223cc00e88bc80c7014c00c802f24d5015601a805300a200bc0858591001a023c02a8201056e047c181830505d60254210949302ca01cc03185c7071e084c68b80d30191018e01a80af00a6014400c810b001e02ac25c801b01f602c40848131048201dc48988e1144a135c15380ef1435015601a805508fe0c1c1828051011e014c0578019005e0a444018063032645140bf8d8880c700bc0298803006a015423f8305001a014404a8065015e00640078063015612e407d80b1021231c412081b3055d018e028810b0b2200342e185c500e6018a02ac051011e014c01a8019005e0bc449f82bb0522302a01ac051001a00d402a809b00ea023c6e9405580aa014c03580f900a20064017806700ea154c2ac83f5126e27644f580b50191019e000805300320a24017880300aa01ac07c806f00a201ec085800d0b2a141c10283c3014e31c41e3898907b2019c67382d31146243c59d844d188d01ae0008053005e01c406483e3006a014408585970012164405d80a31a2e0ebc1a782d300aa04944e4843108c213841b8806b0b82472c0f18c55137d01c657d805080df00d44ef805583a202ba01ac0af00a600bc02a806f001a014404b820d013a026c01a8109021602cc03f816500e2165c0078591011e524c327808b0b8e0dac37984df074208e4a3a82710c5a33f40508b588117003c15480ff022a12e2037c00d00a2015404b820d00a600d4084809b0282042c059807f02ca01c400c802f0b22136426b849f0f2a33e4a49869f0b8e084467e827902c20b0c054405580a202cc006809300a2022c02980350212042c059807f02ca01c40178597001e002402a91cb00de110ca5c8d1708c203fc0358039055215aa037c597005e472c085816500a6003c004859100de0c7c08a84e709c6044c0688821055a171c1a8862d0236032416983130abd01be085802f0b2e472c02983e3015e003c2c880ff047251d415483151bda0b042e380c906d6074465c4055815e014c028808b07c600d4084810b016601fc0b28071005e02940048591001a165423c84dd09b21c8c24e8499017e0b4c06480f90a0e0f0c214941527764ac4227845100aa159c6bf868d03d901560578177280d00d6028807f00a600bc2ca805507c600d40d080c880ab02bc00c824101ba0144006809b0a6e052c176869e806b02bc00c824101ba042c02880b300fe05940298597001e002400680b908f2121407c94b91a2e00d404d806f164900d602880dd006a01c401785970b22472c6f682570b8e01dc0458054817302bc00c824100a202cc00680e90266024e66c8092815f048c02940ad84ae01da050cb21100501fe03880510166014c017810b0b2e003c2c8800d0ade01d404d8093014215641fa8081041a524c8e580c901a601fc12b830501fa12e42e380311b6101d60288075001a1654057407180a200342ca80ad00e201d4057c55b078901c600080ad00a603540c18051016600bc0858597001e00242c8816509c2136c27484e500e20d442218367007a0b4c07c8507019202e42428109015e03fc97a9475041a19a42b38d7f16b2029c63440b980a600bc1b380c915522acc52d868b06e63a0a059c00d0826057a057c1830216003c0a08143015e059426d84e90cda19ba057c421031102b6028810b001a026c049820d292602ec039c053005e042c2cb800f0ade138426d84e90cda1b7c160844301fa032412b80d280e3136c017800f0c8e33e2031c86b02c9014e028802f014a003c0068063147a014c0398a3506d202b405786df14a201c4032809b1422040c31d90d50bba0d5c52285e5145901c6056802f015e1b7c03980a5146a0144059814114a201c419040b3815a00bc05786df014a01cc51a814b05e20c82057c0ad00e600bc052806300a200640578a110166050c0e640b3805e02940318073015e28440568019001e040c0e640ad80e6018c0288597001a02b405786570aba1b7423f809a815f0144032814300dd02b601780a500e628d403180510b2e023c528865700ca0bb4038802f014a0144039808f064228d2047c02f001a1b8c6948d7680e7018c028802f0216165c0078073011e472c32b8d4d0ab2315c33c82f506ce0ddc0b284e909c2110c059408f805e02940398a11015e02b4028810b017600bc0528a1100c6006400784e9011d02be01782cd05b6315c52840ad805e02940398a49015a238c0318a3d142218e413184c700a20064085800f015e040c048808b138a22b40ac80cf03d602e405d89f101a3138c5f440cf83a2456a05cc6ed0442087492d40af805e02940398a11039a) (q (ReplayFast.packedGroup 6 0x68489580871cf2046c89b817f1b261dcc95880030242059a015c0e9204d006600f804d0026172c02f85050c0e2d3c5d383c51bea1f6400380250196401c1f98019221a02640154019a21e0f8c1e385cb19624fdc7399113015e446400c8b7902320e843e38177007a1d04029400980123c3202fc0132221016612080f8803f047c00f804b8d5e00b601280a6803f004c7cc8047039e024492480db2271004e01684250b96004c00f804b001243b2025c013203a004c02c90ef005a007c06b80971cde0dcc02585cb01050166591801f821e004e01684250b96004c004801e806f005c0f0812c803f172c016801307b22bcc281804b091e007c085803700d20f8c02c817d01c23e748408f9a80b338ac73e82491cf500de2e584250012172c1ec8af3011213b40858059225a44c40bf82a52049004e016808100d6024c05d85cb00be037484784850162004c08b83e3289a1f143e581d1195a4ac40b88c970bd64d140bb82390d9e449c32a803680bf00b4040806b012602ec811805f01bb035473a405f80be443489080a182fe0372049c04b01ae025c2e580871ce6390c10f82871835021e1b9808680d702042e5806b03424472035c02d010201ec02785cb01ae068406a806a8103020401640878b0a05f4086408180c63e547ce80d7036a009c715817d26c24ad4a03403383a2011c0518087012a038404980a1006606c416c883502f61c9c70787110fd100b60408f03008a0afc016410f85962bfa040c2bf021e3bac783821f010104860cf941e823f03240318eda821f011401640c7808a3b6a041c4511625007e1ec801f004d01661ec8017009601645ad80831bd60c3c0638f868107012c38082150106043a08ec181005d046e04b805f01990466123848b026902ee02585cb01760f041e2850306b102ee02583f301760d642474009802e01a461c8008822f2e8404b40c983a2032206fc3e501bd044e0bf8da08037181c1e985270a0a044c005801a822b0f946608692822714145b887ab050a04462aa8dd0821f15fc2bb801707b24c1c18e410d8efa501a080c10102cd042e00b83d900d22bcc2ce81e1069d007e00f81d282133fbc0d980a281ab074406a402b87be206421f4019803212f401540bd830e1eac30385050b962b7425080bd0a521aac1bf86a280df01bc3c641058486033a00ac0150021040e14880be81ff06d407ecc1f011d03ee037873881f3087c01d40f388a24072078c1d101df05fc00640ed811a49e45b640c383a202fa000c00105b9002600480c281d3000415840e7801211ea072c001198d038e000929081c300045c740df80022e7a06ec0011035035600092e281a7002463240d180022182067c0010dcd03260008204817f000492540b98012056a05bc0010af502d60008612816700249a140af80124b5a056c001251502ae00082308153000494940a78012494a051c00115cd02860008c20813b0004a1f409b800207ba04bc0091b8902560008c068127000437e409180024982047c001103902360008812811700042c540038002000a044c00910d102060008c6880ff0004937407780124a22008c009002101d6004859880e700546f5838b167e0d92030c0611cf9019e004806680e312a4618406f80021c22035c0091f2e39dc6e28f0a80cf39cc7c98dc51e0d00d6121803480cb12a46d280cb0f3901560be805480c70004607405780020cd202ac0011931014e08280e680a300049968c22807700045c5403988924b2201ac001250d00ce0008dc6806300046ad402f80024f6a016c00127f9009e00482f8803f0e6c1cb401d83aa0004606401b8c0e0f84233845f0b962bac6e84019881e20da007cc8d0071003600092c0801300bc08580090032014402980af006a071c00683e3011a006c0848241004e003c23c8c9701921e0c1f6823f09ba095c01c88ab1426238400f8062801f009c057801900a6006c084824100a200d4006808d01220f8c0e3802f0216165c00783670192325c24280f90102110c05d84e3003a1ffc03b4027815e0064029801b0212090401a8051001a02441f181c7005e042c2cb836b046632e406483f50f0619e427391c90159006e01a8051001a02441f181c7015e014c017810b001e006c1b58233020603f411c84e719721e0c064401b80a200d4006808d07c6015c0e380af00a600bc0048d310192006c23c817102ee05f401d80628037006c0288035001a02440178d4d038e01ec0858597001e040c07e8d0f0c9e13a40b28de50111006e029802f00a2003469880c9006a023404883e3038e02bc00780090b22154c08182eb1bca0adc01d85c500c600b4033400d80a2003402a801b0286019200dc035001a0bac029802f00360d940648057015e00242c882510ffe060c13a803d0b8e018c033817d0a1900360578053005e006c1b280c900aa00640068595004e04241208d4b016d009e017805500a2003c00685950286040c25293e88037015402b80af00a6014400c802f001a0dac00d817f02fa019c031839d03860b4c06480270472090408481431b6e00c404a4027815e00d40e3800d0b2a05d42c2877c8037015401a8051001a01ac00d87ff0412050c64d401b80d600d40fe806f06d6015402b81c7015e014c028807b003236dc084824102de23843ba88090036096c0c18279144a) (ReplayFast.packedGroup 6 0x22c951802308a20004964946502ee0dac0578d83004e38f2057c0271c6d01b600e910d004601b4040911301aa18ac73940438b3e119c02140ada222035c88640ab804e3922043c087004d02a6073911e813f039470e409d816600d601a80f72869003e303801b001e061a04ac047018d01160228f08800b001400385748127023422a834880bb01747cc4087801a510203ac6010b3e01d2042c21f050d01f60318f94801f118c282800f022202ba039ccb302d501c60728ee08087199c3008627018a4b7a01ec0431e0d002e005803c80d3167c23392aa80cb0a4407f40379f9e035c7e5400b804a002c03483d9006e0f0a02ec0431e1901665f6939880a7167c233860116e251fc1da931d06964b7c16184d9061a19fc4744051876a054411a404d80da3212025cc09011d01260089178807701140d980fc807311449c89434806b0fc401580e70109005e04a801716460072016c0110059005e0088017005b0034877402b80e6009405c40178056021c00b802ba1e2007401583f121da40741b28035286900ae05290fb003a0fc45ad80e70d5217d40df90f5057e43cca5a85ef17cd007600890ee802f0074008802b010e005c14880e700ca014200bc0e7002d00ae8af918322a602747d5401d802200ac0168049003a3eb49028f64805b462c7db9177005a4112015d15f230645ac7d582911755005e7db8f2903aa00ac8ca4011802200e402980168073004400b90eb084a43ec7ee91db21d1005e00b801121da035c8784011812a016401d80930022025c0384011a1d62d3c02690fb296a004401c860521f100e60268b4f21f6004401c84ed21f200c404580d104721f243678e6f0096195a01cc44508924b241b98e6e80231b4401c84ed0022164c1e283e30ac2422201cc691211100462238479007200449a340398072111201dc05d0126016401d809480a3007403e80be80772d3c87590fb296a43a4737901d03a21bfc01d805124fe08e487990f721f2180433384ab0ca5025616580228127005c87640878046011c7d3407197720bea032c047008a3b7202cc05900bb009c0324059802e43c48768e6f00b211e424190e921d643e400481d121f64074a5a803b00a21bfc87990f704721ff202cc37306ba1f1c94c80f3085501561488010809345748bb801d1f5100be1488045163100862cf857f073219cc1254017a1d2005c00490fa802f01c401090eb052207442cf802f07b2005c09692ab27320dac1ca844908d6017402c86ff0472217a017c29103a200bc781402b808a0152010c00921f643ac03890f5052207442cf8021010e00ac1ec92ab08d62da2015c291011e1c3c15f81a480430a44004859f06aa0124026802b07b2005c09680212732451c1d5402f808a02fa015c1d1005e040c022802a809307440248faf1c5a0dd4412404983a20f9495b80df0f1a0124747407180e243a2043c2cb018501c6875800921ee43ec148807f203901be9e9808e80cb0394781405da1e22f748444059a1e2332c87c405580de3592024c7c90e560d6c3f4836b013e04b4790403d802e034a01dc11d1cdd00d62288d2a8067459c770402d812a4a02009c21f2789003600984a90019004e00984a7001b50d4006402b9e42060470b401380264234009802b01524462015d0fd0027004c84c80352115004e015802d00264424016c0a9048a00c4885402b801a01341f885052825004e8ed914c80231b440c5400d801a030402e836706d20fbc14e400f80361eaa006c00d00c63e4a006c0631f1e018c00680111f220364009800f1f15004e121802b0156015423c80d9000e003c3d18f7f1c52180461880128057001c0028575001e3e32008c05700c6003406c8fc7048a0044055803b08f2088400387a30c023e7a008c007000a15d47e4400f800e001425480651c02504498f859307de02b40248234801b003c7c9800f21d6003c87e801103ae00340be817f211a39cc03891128023443400887bf2229004601580932231003e00780111f1e007487d4011801e0044065802d1f4600cc3df8fc323b63de2019cfbb1efe01647b5402d8022003c00e91290f7e442c01e84a706d20f8c0194011801e00b47d18011008202c47c8403da21604148a6402d801e007401691290f7e452a016c02300820042015c247019d0076148801c801f00b430385051b4a00f400485cb030e1eac2ba8add08921254250802b00822c341f48bbf078e105c20d800f032a37ec94b808681630a44061404989ce0122057c45f085902160128084815b071498f402980523f7204cc24f2245024e30287b081230f5c0a34089804a15ca043c1dd1d3208dc11e4083843e03ea040c17f000101ae0be800080bf0a1c582404b88f237f2015c6a31cd21aaa009cf611f0a3e2c14a8f88801300ac025802b0a0a00242e58013169e1f6402990ee80270024009805f1fba43ac7818f8f048202b202fc02b0c0e141400484470aea11e49328f8f00be43bc15f811480bf00240158575039e010430385051b4a422405a90ea8037181c28285cb0016001c0128ba7078a006c1eb843f04660d42029c6070b962dba01ec6070b960f2c03a8025017900ae004801321e1007e0648f3c803303247104009803e00240168b4e8013007c00985cb0032447c07280088033006400f804d0026172c0158f0d0176))) (q (ReplayFast.packedGroup 5 0x3c443c99141246e18ac030400d8032035c81190ed00960262005c0332202409400490ef225e31fc89a4005819a002c0068025000a109480380f51a1601fc7b8400ba11e009400580cd014e426a005c02901ae342c803821f00dd001600680050b96002c007400d804211e400986831666167c233800d012201a403a802b033a0d2c04481070a96006c1b5821300a62ab46ec80950e0a04ba015c01300ea01a401084790c02119c1da84450afa032c26c83ad0946155412b8683014a00ac00c81bf057e07345eb8bd50d162f6a015d0fd2212015484540218c02167c233815d00724e1a00dc0210b3e119c02880748027004c8858467030e01a400d4013801200640068013230641e4233803f005601e4762804305fa488a01fc00d23060b3c0759223155a435a009c6010b3e119c034807500261f2c12c83b510ee10bc1a54039876a01d2009c7730f3200e401f80190026005c958877302fa4f5c7af805b2469004e72c8ed900263a5201fc03f0087119c6308043018a001c02c403f88ce2ab43b98039228a006401f8e591d2a03ac736403fa5621dcc9cd824120364ddc855403988ce01e481890fb22361ed48a240338032466a015c0092439007e883804b203d006600b80d501ca007c00c802b01ae00cc01380631c6100ce00f80330031007e01b80190056035c00b803901ca007c0558ef08057005c00c8037001a03540648ea9010e3cca00fc17d274d006601b8019003e039c03e401f806e005c00c801f01ce008c040936f2241007e07380dc8033006400b8037007e032400f802b00c63b8a01fc037002e0064072801f005607449b780ef1e7d00ae072802b0d86023c3b9803f02fe038c080401f803e027c28a801f013e05f40768f40807f018c773401f81e2007c0be808f00022ea200fc0e5003e018c709401f9c460fc43544019806e005c00680190152003400f800d0d8600ac01f8109008d00fe0bf8501007d006601b8017001a006406a8eb0803300dc00b80e701aa003400c4047801a3cf43618f4e807f03847724037a21e01b40088073007e011c038832900c6035464280371f9e02040578f68808f011c027807b065203540568066808f03946428f330102000479a81771de21144964933306d6360c79d403f80da00fc0238c84807f01b4008804d009e035403d808b190a0204000817700ce444c73987b71016139c1b5839f046a00fa026c04d00d9011e0238f92807f1f243de835d06b60ccc23c83e3089200fa039c01100da023403981b500c63f4a046c04d011a49e4045873b01aa39cc04b9021222e11543e0809280e7023493c80a300e501c60318070815f) (q (ReplayFast.packedGroup 4 0xe02080030089001600a8011002e001414880130076008c008801700d63892002c011002e00140be80ed0012452a002c0091d05000600a80170022018c0478023000203543878005052201bc0078030800b002400a80171c7e001472c80851d71003e0b1800e801300240084015803200460088016802706d400c829100ca00c404780010e1e003e0b681a4801b023c64292b1050e068c64e400b8002008a001c0030029001e0018026800b01dc001c0050032001402b8002800b0014008802c800b0f24001c00b000e000c00280cb223e093c888902721e2002463f913e8017001406580032205001e00280cb0006440c0038037001600140658003204e012c89c400b800a032c00380030091001e00280030196085401a805d0045000e00190fd0016003410a80031e0a000c0059107011e1c3c0db802f0136442c5918f908007000c0058005000e003404e8845001e005c7b180a11f35003e005800d0116000c0038017042a211405b8f0f01423baa001c00b000a001c006809d042a21145d1808f24f2003c01e8002801f005c7e88ee102263f4a006c00d01ae43fa005c00b001e0074008c01f21f9003e0068019001e4074004903101e20a44814803b1dd618ac06a8e42801f004400680190012012c6518019043e020c01d82170102) (ReplayFast.packedGroup 1 0x1000e000a000c0010009000e00b80110016005400b8011011e1c3c3cc80230006003402f800f0431)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41927 : (runProg 6 (evenMask 217) (s41927,get4 s41927 0) p41927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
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
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h83 h85 h89 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s41927 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R Z7165 u118 118),(R u1 Z14 1)⟩,⟨(R u96 Z1236 96),Z4450,Z7753,(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z5491,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z6668,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z310,Z3886,(R (R Z7278 u74 74) u118 118),Z310⟩,⟨(R u96 Z1457 96),Z4619,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,Z5728,Z2200,Z2200⟩,⟨Z3104,(R (R Z6791 u13 13) u77 77),Z3104,Z3104⟩⟩,⟨⟨(R Z563 u67 67),Z4115,(R (R (R Z7414 u13 13) u77 77) u83 83),(R Z563 u67 67)⟩,⟨(R u32 Z1642 32),Z4814,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2333,(R Z6046 u82 82),Z2333,Z2333⟩,⟨Z3321,Z6930,Z3321,Z3321⟩⟩,⟨⟨Z999,Z4303,(R Z7537 u82 82),Z999⟩,⟨Z1843,Z5256,Z1843,Z1843⟩,⟨(R u112 Z2482 112),(R (R Z6338 u13 13) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,Z7059,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3794,(R (R (R (R Z7191 u13 13) u74 74) u77 77) u89 89),Z160⟩,⟨Z1316,Z4498,(R Z7790 u118 118),Z1316⟩,⟨(R u112 Z2076 112),Z5538,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2989,Z6724,Z2989,Z2989⟩⟩,⟨⟨Z356,Z3991,(R Z7311 u82 82),Z356⟩,⟨Z1519,Z4662,Z1519,Z1519⟩,⟨Z2226,Z5800,Z2226,Z2226⟩,⟨Z3147,(R Z6815 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z671,Z4162,(R (R Z7447 u13 13) u77 77),Z671⟩,⟨(R u96 Z1658 96),Z4938,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z6146,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,(R Z6953 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u21 Z1050 21),Z4339,(R (R (R Z7583 u83 83) u89 89) u118 118),(R u21 Z1050 21)⟩,⟨Z1864,Z5316,Z1864,Z1864⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6396 u82 82),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3591,(R (R Z7080 u13 13) u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3842,(R (R Z7212 u74 74) u82 82),Z194⟩,⟨Z1374,Z4534,Z1374,Z1374⟩,⟨(R Z2131 u97 97),Z5593,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6748 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z400,Z4034,(R Z7350 u89 89),Z400⟩,⟨(R u96 Z1557 96),Z4710,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2242,Z5865,Z2242,Z2242⟩,⟨Z3191,Z6853,Z3191,Z3191⟩⟩,⟨⟨Z767,Z4211,(R (R (R Z7474 u13 13) u77 77) u118 118),Z767⟩,⟨Z1754,Z5053,Z1754,Z1754⟩,⟨(R u48 Z2407 48),(R Z6212 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,(R Z6996 u118 118),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4371,(R Z7621 u83 83),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5433,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨(R Z2675 u115 115),(R Z6525 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3642,(R Z7101 u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z286,Z3869,(R (R Z7245 u74 74) u89 89),Z286⟩,⟨(R u32 Z1419 32),Z4575,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z5684,Z2165,Z2165⟩,⟨Z3075,Z6769,Z3075,Z3075⟩⟩,⟨⟨Z519,Z4074,Z7386,Z519⟩,⟨(R u32 Z1582 32),Z4767,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),Z5990,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,(R Z6890 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4255,(R (R Z7515 u82 82) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5147,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R (R (R Z6296 u13 13) u77 77) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3463,(R Z7037 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z4407,(R Z7716 u89 89),(R (R Z1199 u83 83) u119 119)⟩,⟨(R Z1976 u118 118),Z5456,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u55 Z2797 55),Z6575,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3688,Z7135,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R Z7174 u74 74) u82 82),(R u65 Z22 65)⟩,⟨(R u96 Z1244 96),Z4462,(R Z7760 u118 118),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z5498,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R Z6688 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z334,Z3923,(R (R (R Z7293 u13 13) u77 77) u82 82),Z334⟩,⟨(R u21 Z1471 21),Z4634,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2207,Z5743,Z2207,Z2207⟩,⟨Z3115,(R Z6796 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z568,Z4126,(R (R (R Z7421 u13 13) u77 77) u83 83),Z568⟩,⟨(R u96 Z1646 96),Z4858,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2348,Z6080,Z2348,Z2348⟩,⟨Z3325,(R (R Z6936 u13 13) u77 77),Z3325,Z3325⟩⟩,⟨⟨Z1014,Z4314,(R Z7549 u82 82),Z1014⟩,⟨Z1847,Z5266,Z1847,Z1847⟩,⟨(R u112 Z2487 112),(R (R Z6346 u13 13) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3521,Z7065,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3813,(R (R (R Z7196 u13 13) u74 74) u77 77),(R (R Z165 u2 2) u3 3)⟩,⟨Z1330,Z4510,Z7821,Z1330⟩,⟨(R Z2105 u9 9),Z5547,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2994,Z6732,Z2994,Z2994⟩⟩,⟨⟨Z366,Z3999,(R Z7318 u82 82),Z366⟩,⟨(R u32 Z1523 32),Z4674,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,Z5827,Z2230,Z2230⟩,⟨Z3155,(R Z6832 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z697,Z4178,(R (R Z7452 u13 13) u77 77),Z697⟩,⟨Z1712,Z4946,Z1712,Z1712⟩,⟨(R u112 Z2386 112),Z6158,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,(R Z6958 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4347,(R Z7590 u83 83),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1868,Z5362,Z1868,Z1868⟩,⟨Z2647,(R Z6410 u83 83),Z2647,Z2647⟩,⟨Z3615,(R Z7085 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3852,(R (R Z7217 u74 74) u83 83),(R u65 Z221 65)⟩,⟨Z1383,Z4542,Z1383,Z1383⟩,⟨Z2136,Z5605,Z2136,Z2136⟩,⟨Z3035,(R (R Z6753 u74 74) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z405,Z4043,Z7356,Z405⟩,⟨(R u96 Z1561 96),Z4718,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2249 48),Z5872,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,(R Z6864 u118 118),Z3207,Z3207⟩⟩,⟨⟨(R Z772 u77 77),Z4223,(R (R (R Z7481 u13 13) u77 77) u118 118),(R Z772 u77 77)⟩,⟨Z1758,Z5069,Z1758,Z1758⟩,⟨(R u48 Z2411 48),(R Z6227 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R Z7004 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1149 21),Z4382,(R Z7690 u89 89),(R u21 Z1149 21)⟩,⟨Z1941,Z5437,Z1941,Z1941⟩,⟨(R Z2679 u115 115),Z6534,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3649,(R Z7106 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z291,Z3874,(R Z7251 u74 74),Z291⟩,⟨(R u32 Z1426 32),Z4586,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,Z5700,Z2176,Z2176⟩,⟨Z3081,Z6776,Z3081,Z3081⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4086,(R (R (R (R Z7398 u13 13) u77 77) u82 82) u83 83),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),Z4785,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z6002,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6896 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4270,(R (R Z7520 u82 82) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5189,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2463 48),(R (R (R Z6308 u13 13) u77 77) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3488,(R (R Z7042 u74 74) u89 89),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1206 32),Z4415,(R (R Z7724 u89 89) u118 118),(R u32 Z1206 32)⟩,⟨(R u101 Z2004 101),Z5461,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z6582 u118 118),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3704,Z7142,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3764,(R Z7179 u74 74),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1255,Z4470,Z7776,Z1255⟩,⟨(R u112 Z2061 112),Z5505,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,Z6712,Z2965,Z2965⟩⟩,⟨⟨Z346,Z3947,(R (R Z7298 u13 13) u77 77),Z346⟩,⟨(R u21 Z1484 21),Z4642,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6803 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z591,Z4138,(R (R (R Z7437 u13 13) u77 77) u89 89),Z591⟩,⟨(R u96 Z1650 96),Z4866,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),(R (R Z6111 u13 13) u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,(R (R (R Z6941 u13 13) u77 77) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4322,(R Z7556 u82 82),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1853,Z5303,Z1853,Z1853⟩,⟨(R u113 Z2510 113),(R (R Z6358 u82 82) u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3553,(R (R (R Z7069 u13 13) u77 77) u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z185,Z3821,(R (R (R Z7201 u13 13) u74 74) u77 77),Z185⟩,⟨(R (R Z1356 u74 74) u89 89),Z4518,(R Z7826 u118 118),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2110,Z5576,Z2110,Z2110⟩,⟨Z2998,(R Z6737 u89 89),Z2998,Z2998⟩⟩,⟨⟨Z380,Z4010,(R Z7325 u83 83),Z380⟩,⟨(R u32 Z1533 32),Z4686,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2234,Z5834,Z2234,Z2234⟩,⟨Z3163,Z6841,Z3163,Z3163⟩⟩,⟨⟨(R Z723 u74 74),Z4190,(R (R Z7458 u13 13) u77 77),(R Z723 u74 74)⟩,⟨(R (R Z1735 u2 2) u50 50),Z4969,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2390 112),(R (R (R Z6174 u13 13) u74 74) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,(R Z6982 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1100 21),Z4355,(R Z7598 u83 83),(R u21 Z1100 21)⟩,⟨(R u101 Z1900 101),Z5414,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6428 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3619,(R (R Z7090 u82 82) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z249,Z3859,(R (R (R Z7222 u74 74) u83 83) u118 118),Z249⟩,⟨(R (R Z1407 u83 83) u89 89),Z4550,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2145,Z5649,Z2145,Z2145⟩,⟨(R Z3047 u115 115),(R Z6758 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z472,Z4054,Z7364,Z472⟩,⟨(R u32 Z1574 32),Z4727,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),Z5958,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u55 Z3222 55),(R Z6869 u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z777,Z4238,(R (R Z7491 u82 82) u83 83),Z777⟩,⟨(R Z1762 u97 97),Z5091,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2431 112),(R Z6276 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,(R Z7017 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4390,(R Z7698 u89 89),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1950,Z5441,Z1950,Z1950⟩,⟨Z2750,Z6548,Z2750,Z2750⟩,⟨Z3656,(R Z7122 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z295,Z3878,(R Z7258 u74 74),Z295⟩,⟨(R u96 Z1440 96),Z4598,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2185 u74 74),Z5707,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3088,(R (R (R Z6780 u13 13) u77 77) u83 83),Z3088,Z3088⟩⟩,⟨⟨Z544,Z4098,(R (R (R Z7404 u13 13) u77 77) u82 82),Z544⟩,⟨(R u96 Z1606 96),Z4803,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2307,(R Z6010 u118 118),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6906 u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4278,(R (R Z7526 u82 82) u118 118),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5209,Z1821,Z1821⟩,⟨(R u112 Z2474 112),(R (R Z6315 u13 13) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,(R Z7047 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1215 32),Z4426,(R Z7736 u118 118),(R u32 Z1215 32)⟩,⟨(R u101 Z2016 101),Z5467,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2866,Z6630,Z2866,Z2866⟩,⟨Z3710,(R Z7153 u118 118),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3771,(R Z7186 u74 74),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4483,(R Z7782 u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5526,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,(R Z6718 u83 83),Z2978,Z2978⟩⟩,⟨⟨(R Z351 u67 67),Z3978,(R (R Z7305 u13 13) u77 77),(R Z351 u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),Z4650,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2219,Z5764,Z2219,Z2219⟩,⟨Z3135,(R Z6808 u83 83),Z3135,Z3135⟩⟩,⟨⟨(R Z613 u74 74),Z4150,(R (R (R Z7442 u13 13) u77 77) u89 89),(R Z613 u74 74)⟩,⟨(R u96 Z1654 96),Z4911,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),(R Z6119 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R (R Z6948 u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z1040 u83 83),Z4331,(R (R Z7578 u83 83) u89 89),(R Z1040 u83 83)⟩,⟨Z1858,Z5309,Z1858,Z1858⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R Z6380 u82 82),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,⟨Z3561,(R (R Z7075 u13 13) u77 77),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3828,(R (R Z7206 u74 74) u82 82),(R Z189 u67 67)⟩,⟨Z1360,Z4526,Z1360,Z1360⟩,⟨Z2121,Z5586,Z2121,Z2121⟩,⟨Z3009,(R Z6743 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z386,Z4023,(R Z7343 u89 89),Z386⟩,⟨(R u96 Z1547 96),Z4702,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2238,Z5849,Z2238,Z2238⟩,⟨Z3181,Z6847,Z3181,Z3181⟩⟩,⟨⟨(R Z746 u13 13),Z4199,(R (R (R Z7469 u13 13) u77 77) u118 118),(R Z746 u13 13)⟩,⟨Z1750,Z4996,Z1750,Z1750⟩,⟨(R u48 Z2403 48),(R (R Z6183 u74 74) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3417,(R Z6989 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z1114,Z4363,(R Z7615 u83 83),Z1114⟩,⟨(R u101 Z1911 101),Z5427,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2671,(R Z6508 u89 89),Z2671,Z2671⟩,⟨Z3635,(R (R Z7096 u83 83) u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z263,Z3863,(R (R Z7239 u74 74) u89 89),Z263⟩,⟨(R (R Z1412 u83 83) u89 89),Z4562,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2158,Z5666,Z2158,Z2158⟩,⟨Z3052,(R Z6763 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4066,Z7377,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),Z4737,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),(R Z5974 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,Z6883,Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4247,(R (R Z7498 u82 82) u83 83),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1787 u3 3),Z5101,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2435 112),Z6288,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3456,Z7025,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4398,(R Z7703 u89 89),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u101 Z1957 101),Z5450,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6560,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3675,Z7128,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z299,Z3882,(R Z7264 u74 74),Z299⟩,⟨(R u96 Z1450 96),Z4610,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5716,Z2189,Z2189⟩,⟨Z3098,(R (R Z6786 u13 13) u77 77),Z3098,Z3098⟩⟩,⟨⟨Z557,Z4107,(R (R (R Z7409 u13 13) u77 77) u82 82),Z557⟩,⟨(R u32 Z1629 32),Z4809,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u101 Z2326 101),Z6026,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3317,(R Z6914 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z990,Z4294,(R Z7532 u82 82),Z990⟩,⟨Z1839,Z5231,Z1839,Z1839⟩,⟨(R u112 Z2478 112),(R (R Z6326 u13 13) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,(R (R Z7053 u13 13) u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u32 Z1221 32),Z4435,Z7748,(R u32 Z1221 32)⟩,⟨Z2030,Z5480,Z2030,Z2030⟩,⟨(R (R Z2890 u118 118) u119 119),Z6648,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3724,(R Z7158 u118 118),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3756,Z7170,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1238 96),Z4454,(R Z7754 u118 118),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z5492,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2930 113),Z6672,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z320,Z3911,(R Z7280 u74 74),Z320⟩,⟨(R u96 Z1458 96),Z4622,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z5730,Z2203,Z2203⟩,⟨Z3105,(R (R Z6792 u13 13) u77 77),Z3105,Z3105⟩⟩,⟨⟨(R Z564 u67 67),Z4118,(R (R (R Z7416 u13 13) u77 77) u83 83),(R Z564 u67 67)⟩,⟨(R u96 Z1643 96),Z4816,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u101 Z2335 101),(R Z6048 u82 82),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3322,(R (R (R Z6932 u13 13) u77 77) u82 82),Z3322,Z3322⟩⟩,⟨⟨Z1001,Z4306,(R Z7538 u82 82),Z1001⟩,⟨Z1844,Z5257,Z1844,Z1844⟩,⟨(R u112 Z2483 112),(R (R Z6340 u13 13) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,Z7061,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3799,(R (R (R Z7192 u13 13) u74 74) u77 77),Z161⟩,⟨Z1317,Z4499,Z7796,Z1317⟩,⟨Z2079,Z5540,Z2079,Z2079⟩,⟨Z2991,Z6725,Z2991,Z2991⟩⟩,⟨⟨Z357,Z3994,(R Z7313 u82 82),Z357⟩,⟨(R u32 Z1520 32),Z4666,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2227,Z5813,Z2227,Z2227⟩,⟨Z3152,(R Z6816 u83 83),Z3152,Z3152⟩⟩,⟨⟨(R Z692 u13 13),Z4166,(R (R (R Z7448 u13 13) u77 77) u118 118),(R Z692 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4939,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2377 112),Z6148,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3372,(R (R Z6954 u82 82) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u21 Z1056 21),Z4342,(R (R Z7585 u83 83) u89 89),(R u21 Z1056 21)⟩,⟨Z1865,Z5330,Z1865,Z1865⟩,⟨Z2628,(R Z6398 u82 82),Z2628,Z2628⟩,⟨Z3596,(R (R Z7081 u13 13) u77 77),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R (R Z7213 u74 74) u82 82),(R u1 Z195 1)⟩,⟨Z1375,Z4535,Z1375,Z1375⟩,⟨(R Z2133 u97 97),Z5597,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3026,(R (R (R Z6749 u13 13) u74 74) u77 77),Z3026,Z3026⟩⟩,⟨⟨Z401,Z4035,(R Z7351 u89 89),Z401⟩,⟨(R u96 Z1558 96),Z4711,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2243 48),Z5868,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3194,Z6854,Z3194,Z3194⟩⟩,⟨⟨Z768,Z4214,(R (R Z7476 u13 13) u77 77),Z768⟩,⟨Z1755,Z5056,Z1755,Z1755⟩,⟨(R u48 Z2408 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,Z6999,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4374,(R (R Z7624 u83 83) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z5434,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨(R Z2676 u115 115),(R Z6526 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3644,(R (R Z7102 u83 83) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z287,Z3870,(R (R Z7246 u74 74) u89 89),Z287⟩,⟨(R u32 Z1420 32),Z4578,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z5686,Z2167,Z2167⟩,⟨Z3077,Z6770,Z3077,Z3077⟩⟩,⟨⟨Z522,Z4078,(R Z7389 u118 118),Z522⟩,⟨(R u96 Z1599 96),Z4774,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),Z5992,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3261 u119 119),Z6891,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z894,Z4258,(R (R Z7516 u82 82) u89 89),Z894⟩,⟨(R (R Z1812 u97 97) u115 115),Z5158,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2458 48),(R (R (R Z6298 u13 13) u77 77) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3464,(R (R (R Z7038 u13 13) u74 74) u77 77),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4410,(R Z7717 u89 89),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1977,Z5457,Z1977,Z1977⟩,⟨(R u55 Z2807 55),Z6576,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3697,Z7136,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R (R Z7175 u74 74) u83 83),(R u65 Z28 65)⟩,⟨(R u96 Z1245 96),Z4463,(R Z7761 u118 118),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z5499,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z6702,Z2958,Z2958⟩⟩,⟨⟨Z335,Z3927,(R (R (R Z7294 u13 13) u77 77) u83 83),Z335⟩,⟨(R u21 Z1475 21),Z4635,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2209,Z5747,Z2209,Z2209⟩,⟨Z3121,(R Z6797 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z587,Z4130,(R (R (R Z7422 u13 13) u77 77) u83 83),Z587⟩,⟨(R u96 Z1647 96),Z4860,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),(R Z6084 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R (R Z6937 u13 13) u77 77),Z3326,Z3326⟩⟩,⟨⟨Z1015,Z4315,(R Z7551 u82 82),Z1015⟩,⟨Z1848,Z5267,Z1848,Z1848⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6348 u13 13) u77 77),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3522,Z7066,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z181,Z3817,(R (R (R (R Z7197 u13 13) u74 74) u77 77) u118 118),Z181⟩,⟨Z1333,Z4511,Z7822,Z1333⟩,⟨(R (R Z2107 u9 9) u57 57),Z5557,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2995,(R (R Z6733 u13 13) u77 77),Z2995,Z2995⟩⟩,⟨⟨Z377,Z4002,(R Z7319 u82 82),Z377⟩,⟨(R u32 Z1530 32),Z4678,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2231,Z5830,Z2231,Z2231⟩,⟨Z3156,(R Z6833 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4182,(R (R Z7454 u13 13) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1723,Z4953,Z1723,Z1723⟩,⟨(R u112 Z2387 112),Z6160,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,(R Z6965 u83 83),Z3388,Z3388⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4350,(R Z7591 u83 83),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1869,Z5374,Z1869,Z1869⟩,⟨Z2648,(R Z6414 u83 83),Z2648,Z2648⟩,⟨Z3616,(R Z7086 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3854,(R (R Z7218 u74 74) u83 83),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1385,Z4543,Z1385,Z1385⟩,⟨Z2139,Z5607,Z2139,Z2139⟩,⟨Z3041,(R Z6754 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z447 65),Z4046,Z7359,(R u65 Z447 65)⟩,⟨Z1570,Z4719,Z1570,Z1570⟩,⟨(R u48 Z2253 48),(R (R Z5895 u13 13) u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3208 u118 118),Z6866,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z773 u77 77),Z4226,(R (R (R Z7482 u13 13) u77 77) u118 118),(R Z773 u77 77)⟩,⟨(R Z1759 u97 97),Z5071,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2428 112),(R Z6228 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,Z7006,Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1151 21),Z4383,(R Z7691 u89 89),(R u21 Z1151 21)⟩,⟨Z1943,Z5438,Z1943,Z1943⟩,⟨(R u113 (R u101 Z2724 101) 113),Z6536,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3651,(R Z7118 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z292,Z3875,(R (R Z7252 u74 74) u118 118),Z292⟩,⟨(R u32 Z1430 32),Z4587,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,Z5704,Z2179,Z2179⟩,⟨Z3082,Z6777,Z3082,Z3082⟩⟩,⟨⟨Z539,Z4090,(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),Z539⟩,⟨(R u96 Z1603 96),Z4799,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2292,Z6005,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6902 u13 13) u74 74) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4271,(R Z7522 u82 82),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5192,Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R (R Z6310 u13 13) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R Z7043 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1209 32),Z4418,(R Z7730 u89 89),(R u32 Z1209 32)⟩,⟨(R u101 Z2007 101),Z5462,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z6584 u118 118),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3706,Z7143,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3765,(R Z7181 u74 74),(R u65 Z62 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4474,(R Z7777 u118 118),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2064 112),Z5506,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6713,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z3959,(R (R Z7301 u13 13) u77 77),(R Z347 u67 67)⟩,⟨(R Z1489 u13 13),Z4643,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2214,Z5751,Z2214,Z2214⟩,⟨Z3132,(R Z6804 u82 82),Z3132,Z3132⟩⟩,⟨⟨Z600,Z4142,(R (R (R Z7438 u13 13) u77 77) u89 89),Z600⟩,⟨(R u96 Z1651 96),Z4900,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),(R (R Z6112 u13 13) u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,(R (R Z6943 u13 13) u77 77),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4326,(R (R Z7558 u82 82) u118 118),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1854,Z5305,Z1854,Z1854⟩,⟨(R u113 Z2515 113),(R (R Z6360 u82 82) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3555,(R (R (R Z7071 u13 13) u77 77) u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z186,Z3823,(R (R (R Z7202 u74 74) u82 82) u83 83),Z186⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4519,(R Z7834 u118 118),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2113,Z5582,Z2113,Z2113⟩,⟨Z2999,Z6738,Z2999,Z2999⟩⟩,⟨⟨Z382,Z4014,(R Z7326 u83 83),Z382⟩,⟨(R u32 Z1534 32),Z4690,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2235,Z5836,Z2235,Z2235⟩,⟨Z3166,Z6842,Z3166,Z3166⟩⟩,⟨⟨Z724,Z4194,(R (R Z7459 u13 13) u77 77),Z724⟩,⟨(R (R Z1736 u2 2) u50 50),Z4979,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2399,(R (R (R Z6175 u13 13) u74 74) u77 77),Z2399,Z2399⟩,⟨Z3395,(R Z6985 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1101 21),Z4358,(R Z7599 u83 83),(R u21 Z1101 21)⟩,⟨(R u101 Z1901 101),Z5417,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2665,(R Z6448 u83 83),Z2665,Z2665⟩,⟨Z3620,(R Z7092 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z256,Z3860,(R (R Z7224 u74 74) u83 83),Z256⟩,⟨(R (R Z1408 u83 83) u89 89),Z4551,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2146,Z5652,Z2146,Z2146⟩,⟨(R Z3049 u115 115),(R (R Z6759 u74 74) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z475,Z4058,Z7367,Z475⟩,⟨(R u32 Z1575 32),Z4730,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),(R Z5963 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u55 Z3225 55),Z6871,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4239,(R (R Z7492 u82 82) u83 83),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1763 u97 97),Z5095,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2432 112),Z6284,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,Z7020,Z3452,Z3452⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4391,(R Z7699 u89 89),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1951 101),Z5442,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2754,(R Z6550 u118 118),Z2754,Z2754⟩,⟨Z3658,(R (R Z7123 u89 89) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z296,Z3879,(R Z7259 u74 74),Z296⟩,⟨(R u96 Z1444 96),Z4602,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2186 u74 74),Z5709,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3092,(R (R (R Z6782 u13 13) u77 77) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z545,Z4102,(R (R (R Z7405 u13 13) u77 77) u82 82),Z545⟩,⟨(R u96 Z1607 96),Z4806,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2316 u37 37),(R Z6012 u118 118),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6907 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4282,(R Z7528 u82 82),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z5217,Z1822,Z1822⟩,⟨(R u112 Z2475 112),(R (R Z6316 u13 13) u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,(R Z7050 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1216 32),Z4427,Z7738,(R u32 Z1216 32)⟩,⟨(R u101 Z2018 101),Z5468,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2885,Z6632,Z2885,Z2885⟩,⟨Z3712,Z7155,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3773,(R Z7187 u74 74),Z141⟩,⟨Z1307,Z4486,Z7784,Z1307⟩,⟨(R u112 Z2071 112),Z5529,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R Z6720 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z352 u67 67),Z3982,(R (R Z7306 u13 13) u77 77),(R Z352 u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4654,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2223,Z5767,Z2223,Z2223⟩,⟨Z3137,(R Z6809 u83 83),Z3137,Z3137⟩⟩,⟨⟨(R Z614 u74 74),Z4154,(R (R (R Z7443 u13 13) u77 77) u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1655 96),Z4921,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),(R Z6125 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,(R Z6949 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z1041 u82 82),Z4334,(R (R Z7579 u83 83) u89 89),(R Z1041 u82 82)⟩,⟨Z1859,Z5310,Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R (R Z6384 u82 82) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,(R (R Z7076 u13 13) u77 77),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3829,(R (R Z7208 u74 74) u82 82),(R Z190 u67 67)⟩,⟨Z1362,Z4527,Z1362,Z1362⟩,⟨Z2122,Z5588,Z2122,Z2122⟩,⟨Z3018,Z6745,Z3018,Z3018⟩⟩,⟨⟨Z389,Z4026,(R Z7344 u89 89),Z389⟩,⟨(R u96 Z1548 96),Z4703,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2239,Z5852,Z2239,Z2239⟩,⟨Z3182,Z6849,Z3182,Z3182⟩⟩,⟨⟨(R Z747 u13 13),Z4202,(R (R Z7471 u13 13) u77 77),(R Z747 u13 13)⟩,⟨Z1751,Z5001,Z1751,Z1751⟩,⟨(R u48 Z2404 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3418,(R Z6990 u89 89),Z3418,Z3418⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4366,(R Z7616 u83 83),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1912 101),Z5429,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2672,(R Z6512 u89 89),Z2672,Z2672⟩,⟨Z3637,(R Z7097 u83 83),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z267,Z3864,(R (R Z7241 u74 74) u89 89),Z267⟩,⟨Z1413,Z4566,Z1413,Z1413⟩,⟨Z2159,Z5671,Z2159,Z2159⟩,⟨Z3054,(R Z6765 u82 82),Z3054,Z3054⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4067,(R Z7378 u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1579 32),Z4741,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),(R Z5977 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3253,(R (R Z6886 u13 13) u77 77),Z3253,Z3253⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4250,(R (R Z7499 u82 82) u83 83),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5137,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2436 112),Z6292,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3458,(R Z7028 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4402,(R Z7712 u89 89),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u101 Z1959 101),Z5453,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6564,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3679,Z7130,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z300,Z3883,(R Z7272 u74 74),Z300⟩,⟨(R u96 Z1451 96),Z4614,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2191,Z5721,Z2191,Z2191⟩,⟨Z3099,(R (R Z6787 u13 13) u77 77),Z3099,Z3099⟩⟩,⟨⟨(R Z559 u67 67),Z4110,(R (R (R Z7410 u13 13) u77 77) u82 82),(R Z559 u67 67)⟩,⟨(R u32 Z1633 32),Z4810,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2327,(R Z6035 u74 74),Z2327,Z2327⟩,⟨Z3318,(R Z6915 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z991,Z4298,(R Z7533 u82 82),Z991⟩,⟨Z1840,Z5235,Z1840,Z1840⟩,⟨(R u112 Z2479 112),(R (R Z6328 u13 13) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,(R Z7054 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u96 Z1229 96),Z4438,(R Z7749 u118 118),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z5483,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u118 118),Z6652,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3733,Z7160,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7171,(R u65 Z20 65)⟩,⟨(R u96 Z1241 96),Z4455,Z7756,(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z5495,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2933 113),(R Z6680 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3915,(R (R Z7284 u74 74) u118 118),(R Z323 u3 3)⟩,⟨Z1463,Z4626,Z1463,Z1463⟩,⟨Z2204,Z5731,Z2204,Z2204⟩,⟨Z3108,(R (R Z6793 u82 82) u83 83),Z3108,Z3108⟩⟩,⟨⟨Z565,Z4119,(R (R (R Z7417 u13 13) u77 77) u83 83),Z565⟩,⟨(R u96 Z1644 96),Z4828,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u101 Z2338 101),(R Z6060 u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3323,(R (R (R Z6933 u13 13) u77 77) u83 83),Z3323,Z3323⟩⟩,⟨⟨Z1005,Z4310,(R Z7546 u82 82),Z1005⟩,⟨Z1845,Z5263,Z1845,Z1845⟩,⟨(R u112 Z2484 112),(R (R Z6342 u13 13) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,Z7062,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3800,(R (R (R Z7193 u13 13) u74 74) u77 77),(R (R Z163 u2 2) u3 3)⟩,⟨Z1322,Z4502,(R Z7818 u118 118),Z1322⟩,⟨Z2083,Z5541,Z2083,Z2083⟩,⟨Z2992,(R Z6726 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z359,Z3995,(R Z7314 u82 82),Z359⟩,⟨(R u32 Z1521 32),Z4670,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2228,Z5816,Z2228,Z2228⟩,⟨Z3153,(R Z6829 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R Z694 u13 13),Z4174,(R (R Z7450 u13 13) u77 77),(R Z694 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4940,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2378 112),(R Z6150 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3378,(R Z6956 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4343,(R (R Z7586 u83 83) u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1866,Z5345,Z1866,Z1866⟩,⟨Z2645,(R Z6400 u82 82),Z2645,Z2645⟩,⟨Z3613,(R (R Z7082 u82 82) u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3848,(R (R Z7214 u74 74) u82 82),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1376,Z4538,Z1376,Z1376⟩,⟨(R Z2134 u97 97),Z5598,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3031,(R (R Z6750 u74 74) u82 82),Z3031,Z3031⟩⟩,⟨⟨Z403,Z4038,Z7353,Z403⟩,⟨(R u96 Z1559 96),Z4714,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2247 48),Z5870,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3205 u118 118),Z6855,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z770,Z4218,(R (R Z7478 u13 13) u77 77),Z770⟩,⟨Z1756,Z5062,Z1756,Z1756⟩,⟨(R u48 Z2409 48),(R Z6224 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3432,Z7002,Z3432,Z3432⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4378,(R Z7630 u83 83),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5435,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R Z2677 u115 115),(R Z6528 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3645,(R Z7104 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z288,Z3872,(R (R Z7247 u74 74) u89 89),Z288⟩,⟨(R u32 Z1424 32),Z4579,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2168,Z5692,Z2168,Z2168⟩,⟨Z3078,Z6772,Z3078,Z3078⟩⟩,⟨⟨Z531,Z4079,(R Z7390 u118 118),Z531⟩,⟨(R u96 Z1600 96),Z4780,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z5994,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3262 u119 119),Z6894,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4262,(R (R (R Z7517 u82 82) u89 89) u118 118),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5163,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2459 48),(R (R (R Z6300 u13 13) u77 77) u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3465,(R (R Z7039 u74 74) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z1201,Z4411,(R Z7720 u89 89),Z1201⟩,⟨(R u55 Z1996 55),Z5459,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6578,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3699,Z7138,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R (R Z7177 u74 74) u89 89),(R u65 Z29 65)⟩,⟨(R u96 Z1247 96),Z4466,(R Z7762 u118 118),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z5501,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z6704,Z2959,Z2959⟩⟩,⟨⟨Z336,Z3931,(R (R (R Z7296 u13 13) u77 77) u89 89),Z336⟩,⟨(R u21 Z1477 21),Z4638,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2210,Z5748,Z2210,Z2210⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6799 u82 82),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z588,Z4131,(R (R (R Z7434 u13 13) u77 77) u89 89),Z588⟩,⟨(R u96 Z1648 96),Z4861,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),(R Z6102 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R (R Z6939 u13 13) u77 77),Z3327,Z3327⟩⟩,⟨⟨Z1034,Z4318,(R Z7554 u82 82),Z1034⟩,⟨Z1850,Z5269,Z1850,Z1850⟩,⟨(R u113 Z2507 113),(R (R Z6350 u82 82) u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,Z7067,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z182,Z3818,(R (R (R Z7199 u13 13) u74 74) u77 77),Z182⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4514,(R Z7824 u118 118),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5564,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2996,(R Z6734 u82 82),Z2996,Z2996⟩⟩,⟨⟨Z378,Z4006,(R (R Z7321 u83 83) u89 89),Z378⟩,⟨(R u32 Z1531 32),Z4679,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,Z5831,Z2232,Z2232⟩,⟨Z3157,(R Z6836 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4186,(R (R Z7455 u13 13) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R Z1733 u50 50),Z4959,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2388 112),Z6164,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,(R (R Z6966 u83 83) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z1095,Z4351,(R Z7594 u83 83),Z1095⟩,⟨Z1870,Z5378,Z1870,Z1870⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6425 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3617,(R Z7088 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3855,(R (R Z7220 u74 74) u83 83),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1396,Z4546,Z1396,Z1396⟩,⟨Z2141,Z5624,Z2141,Z2141⟩,⟨Z3044,(R Z6755 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4047,Z7360,(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨Z1572,Z4722,Z1572,Z1572⟩,⟨(R u48 Z2254 48),Z5955,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),Z6867,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z774 u77 77),Z4230,(R (R Z7488 u13 13) u77 77),(R Z774 u77 77)⟩,⟨(R Z1760 u97 97),Z5078,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2429 112),(R Z6232 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,Z7008,Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1159 21),Z4386,(R Z7694 u89 89),(R u21 Z1159 21)⟩,⟨(R Z1946 u37 37),Z5439,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2748,Z6544,Z2748,Z2748⟩,⟨Z3653,(R Z7119 u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z293,Z3876,(R Z7254 u74 74),Z293⟩,⟨(R u32 Z1431 32),Z4590,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,Z5705,Z2183,Z2183⟩,⟨Z3086,Z6778,Z3086,Z3086⟩⟩,⟨⟨Z541,Z4091,(R (R (R Z7401 u13 13) u77 77) u82 82),Z541⟩,⟨(R u96 Z1604 96),Z4800,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z6006,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6903 u74 74) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z941,Z4274,(R Z7524 u82 82),Z941⟩,⟨Z1819,Z5196,Z1819,Z1819⟩,⟨(R u112 Z2472 112),(R (R Z6311 u13 13) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,(R Z7044 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1210 32),Z4419,Z7734,(R u32 Z1210 32)⟩,⟨Z2010,Z5463,Z2010,Z2010⟩,⟨Z2840,Z6592,Z2840,Z2840⟩,⟨Z3707,Z7144,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3767,(R Z7182 u74 74),(R u65 Z65 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4478,Z7779,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5508,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6714 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z3971,(R (R (R Z7302 u13 13) u77 77) u118 118),(R Z348 u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4646,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2217,Z5757,Z2217,Z2217⟩,⟨Z3133,(R Z6805 u82 82),Z3133,Z3133⟩⟩,⟨⟨Z601,Z4146,(R (R (R (R Z7439 u13 13) u77 77) u89 89) u118 118),Z601⟩,⟨(R u96 Z1652 96),Z4903,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),(R Z6115 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R (R Z6944 u13 13) u77 77),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4327,(R (R Z7560 u82 82) u118 118),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1856,Z5306,Z1856,Z1856⟩,⟨(R u113 Z2517 113),(R Z6376 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3559,(R (R Z7072 u13 13) u77 77),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z187,Z3825,(R (R (R Z7204 u74 74) u82 82) u89 89),Z187⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4522,(R Z7848 u118 118),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2116,Z5583,Z2116,Z2116⟩,⟨Z3005,Z6739,Z3005,Z3005⟩⟩,⟨⟨Z383,Z4018,(R Z7329 u83 83),Z383⟩,⟨(R u32 Z1535 32),Z4695,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨Z3167,(R Z6843 u118 118),Z3167,Z3167⟩⟩,⟨⟨Z743,Z4195,(R (R Z7460 u13 13) u77 77),Z743⟩,⟨(R (R Z1737 u2 2) u50 50),Z4981,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2401,(R (R (R Z6176 u13 13) u74 74) u77 77),Z2401,Z2401⟩,⟨Z3399,(R Z6986 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1102 21),Z4359,(R (R Z7600 u83 83) u118 118),(R u21 Z1102 21)⟩,⟨(R u101 Z1905 101),Z5418,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2668,(R Z6496 u89 89),Z2668,Z2668⟩,⟨Z3632,(R Z7093 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z261,Z3861,(R (R Z7225 u74 74) u83 83),Z261⟩,⟨(R Z1409 u89 89),Z4554,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2156,Z5658,Z2156,Z2156⟩,⟨(R Z3050 u115 115),(R Z6761 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z478,Z4062,Z7368,Z478⟩,⟨(R u32 Z1576 32),Z4731,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),(R Z5964 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,Z6872,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4242,(R (R Z7494 u82 82) u83 83),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5097,Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z6285,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3454,Z7021,Z3454,Z3454⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4394,(R (R Z7700 u89 89) u118 118),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1954 101),Z5443,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6552 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3660,(R Z7125 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z297,Z3880,(R Z7262 u74 74),Z297⟩,⟨(R u96 Z1445 96),Z4606,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2187 u74 74),Z5713,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3093,(R (R Z6783 u13 13) u77 77),Z3093,Z3093⟩⟩,⟨⟨Z548,Z4103,(R (R (R (R Z7406 u13 13) u77 77) u82 82) u118 118),Z548⟩,⟨(R u96 Z1608 96),Z4807,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2318 u13 13),Z6020,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6911 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4286,(R Z7529 u82 82),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5223,Z1828,Z1828⟩,⟨(R u112 Z2476 112),(R (R Z6322 u13 13) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,(R Z7051 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1218 32),Z4430,Z7739,(R u32 Z1218 32)⟩,⟨Z2021,Z5469,Z2021,Z2021⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z6636 u118 118),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3716,Z7156,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3774,(R (R (R (R Z7188 u13 13) u74 74) u77 77) u82 82),Z158⟩,⟨Z1312,Z4490,Z7786,Z1312⟩,⟨(R u112 Z2073 112),Z5531,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z6721,Z2985,Z2985⟩⟩,⟨⟨Z353,Z3986,(R (R Z7307 u82 82) u83 83),Z353⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4658,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2224,Z5785,Z2224,Z2224⟩,⟨Z3139,(R Z6811 u83 83),Z3139,Z3139⟩⟩,⟨⟨Z616,Z4155,(R (R Z7444 u13 13) u77 77),Z616⟩,⟨(R u96 Z1656 96),Z4924,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),(R Z6127 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R Z6950 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1044 21),Z4335,(R (R Z7581 u83 83) u89 89),(R u21 Z1044 21)⟩,⟨Z1860,Z5312,Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z6392 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,(R (R (R Z7077 u13 13) u77 77) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3830,(R (R Z7209 u74 74) u82 82),(R Z191 u67 67)⟩,⟨Z1371,Z4530,Z1371,Z1371⟩,⟨Z2128,Z5591,Z2128,Z2128⟩,⟨(R (R Z3020 u51 51) u57 57),Z6746,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z392,Z4030,(R Z7346 u89 89),Z392⟩,⟨(R u96 Z1549 96),Z4706,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2240,Z5859,Z2240,Z2240⟩,⟨Z3184,Z6850,Z3184,Z3184⟩⟩,⟨⟨(R Z748 u13 13),Z4206,(R (R Z7472 u13 13) u77 77),(R Z748 u13 13)⟩,⟨Z1752,Z5002,Z1752,Z1752⟩,⟨(R u48 Z2405 48),(R Z6194 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3420,Z6994,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4367,(R Z7617 u83 83),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5431,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2673,(R (R Z6516 u89 89) u118 118),Z2673,Z2673⟩,⟨Z3639,(R Z7098 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3866,(R (R Z7242 u74 74) u89 89),(R Z270 u2 2)⟩,⟨(R u32 Z1414 32),Z4570,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2162,Z5679,Z2162,Z2162⟩,⟨Z3073,(R Z6766 u83 83),Z3073,Z3073⟩⟩,⟨⟨Z512,Z4070,Z7380,Z512⟩,⟨(R u32 Z1580 32),Z4753,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),(R Z5978 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3256,(R Z6887 u82 82),Z3256,Z3256⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4251,(R (R Z7512 u82 82) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5138,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2437 112),(R (R (R Z6294 u13 13) u77 77) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3460,(R Z7029 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4403,(R (R Z7713 u89 89) u118 118),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1963,Z5454,Z1963,Z1963⟩,⟨(R u55 Z2795 55),Z6568,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3683,Z7131,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z308,Z3884,(R (R Z7273 u74 74) u118 118),Z308⟩,⟨(R u96 Z1452 96),Z4615,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2192,Z5723,Z2192,Z2192⟩,⟨Z3101,(R (R (R Z6788 u13 13) u77 77) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R Z560 u67 67),Z4111,(R (R (R (R Z7412 u13 13) u77 77) u83 83) u89 89),(R Z560 u67 67)⟩,⟨(R u32 Z1638 32),Z4811,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u101 Z2329 101),Z6040,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3319,(R Z6916 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z992,Z4299,(R (R Z7534 u82 82) u118 118),Z992⟩,⟨Z1841,Z5241,Z1841,Z1841⟩,⟨(R u112 Z2480 112),(R (R (R Z6330 u13 13) u77 77) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,(R Z7055 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z1232 96),Z4442,Z7751,(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z5484,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),(R Z6656 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3735,Z7161,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R (R Z7173 u13 13) u74 74) u77 77),(R u65 Z21 65)⟩,⟨(R u96 Z1242 96),Z4458,Z7757,(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z5496,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),(R Z6684 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3919,(R Z7291 u74 74),(R Z326 u3 3)⟩,⟨Z1466,Z4631,Z1466,Z1466⟩,⟨Z2205,Z5734,Z2205,Z2205⟩,⟨Z3109,(R (R Z6795 u82 82) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z567,Z4122,(R (R (R (R Z7418 u13 13) u77 77) u83 83) u118 118),Z567⟩,⟨(R u96 Z1645 96),Z4848,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2344 u77 77),Z6063,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3324,(R (R (R Z6935 u13 13) u77 77) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z1010,Z4311,(R (R Z7547 u82 82) u118 118),Z1010⟩,⟨Z1846,Z5264,Z1846,Z1846⟩,⟨(R u112 Z2485 112),(R (R Z6344 u13 13) u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,(R Z7063 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3810,(R (R (R Z7195 u13 13) u74 74) u77 77),(R (R Z164 u2 2) u3 3)⟩,⟨Z1327,Z4506,Z7820,Z1327⟩,⟨Z2084,Z5543,Z2084,Z2084⟩,⟨Z2993,Z6729,Z2993,Z2993⟩⟩,⟨⟨Z365,Z3998,(R Z7317 u82 82),Z365⟩,⟨(R u32 Z1522 32),Z4671,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,Z5825,Z2229,Z2229⟩,⟨Z3154,(R Z6830 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R Z695 u13 13),Z4175,(R (R Z7451 u13 13) u77 77),(R Z695 u13 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4945,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2385 112),(R Z6152 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,(R Z6957 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4346,(R Z7588 u83 83),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1867,Z5357,Z1867,Z1867⟩,⟨Z2646,(R (R Z6406 u83 83) u89 89),Z2646,Z2646⟩,⟨Z3614,(R (R Z7084 u82 82) u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3849,(R (R (R Z7216 u74 74) u83 83) u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1380,Z4539,Z1380,Z1380⟩,⟨(R Z2135 u97 97),Z5604,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3032,(R (R Z6751 u74 74) u83 83),Z3032,Z3032⟩⟩,⟨⟨Z404,Z4042,Z7355,Z404⟩,⟨(R u96 Z1560 96),Z4715,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),Z5871,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3206 u118 118),Z6863,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z771 u77 77),Z4222,(R (R (R Z7480 u13 13) u77 77) u118 118),(R Z771 u77 77)⟩,⟨Z1757,Z5068,Z1757,Z1757⟩,⟨(R u48 Z2410 48),(R Z6226 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,Z7003,Z3433,Z3433⟩⟩,⟨⟨Z1148,Z4379,(R Z7688 u89 89),Z1148⟩,⟨Z1924,Z5436,Z1924,Z1924⟩,⟨(R Z2678 u115 115),(R Z6532 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3647,(R Z7105 u83 83),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z289,Z3873,(R Z7250 u74 74),Z289⟩,⟨(R u32 Z1425 32),Z4582,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,Z5697,Z2170,Z2170⟩,⟨Z3080,Z6773,Z3080,Z3080⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4082,Z7395,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),Z4782,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z5996,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,Z6895,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4266,(R (R Z7519 u82 82) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5176,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2460 48),(R (R (R Z6306 u13 13) u77 77) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3467,(R (R Z7040 u74 74) u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z1203 32),Z4414,(R Z7721 u89 89),(R u32 Z1203 32)⟩,⟨(R Z1999 u37 37),Z5460,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6580,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3703,(R Z7140 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7178 u74 74),(R u65 Z31 65)⟩,⟨Z1250,Z4467,Z7766,Z1250⟩,⟨(R u112 Z2058 112),Z5502,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z6708,Z2962,Z2962⟩⟩,⟨⟨Z340,Z3943,(R (R Z7297 u13 13) u77 77),Z340⟩,⟨(R u21 Z1481 21),Z4639,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2211,Z5749,Z2211,Z2211⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6800 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z590,Z4134,(R (R (R Z7435 u13 13) u77 77) u89 89),Z590⟩,⟨(R u96 Z1649 96),Z4865,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),(R (R Z6110 u13 13) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R (R Z6940 u13 13) u77 77),Z3328,Z3328⟩⟩,⟨⟨Z1035,Z4319,(R Z7555 u82 82),Z1035⟩,⟨Z1852,Z5271,Z1852,Z1852⟩,⟨(R u113 Z2508 113),(R (R Z6351 u82 82) u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,(R (R (R Z7068 u13 13) u77 77) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z184,Z3820,(R (R (R Z7200 u13 13) u74 74) u77 77),Z184⟩,⟨(R (R Z1355 u82 82) u89 89),Z4515,(R Z7825 u118 118),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5574,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2997,(R Z6735 u83 83),Z2997,Z2997⟩⟩,⟨⟨Z379,Z4007,(R Z7323 u83 83),Z379⟩,⟨(R u32 Z1532 32),Z4682,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2233,Z5833,Z2233,Z2233⟩,⟨Z3158,(R Z6837 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z721 u77 77),Z4187,(R (R (R Z7456 u13 13) u77 77) u118 118),(R Z721 u77 77)⟩,⟨(R Z1734 u2 2),Z4962,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2389 112),Z6168,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,(R Z6969 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1096 21),Z4354,(R Z7595 u83 83),(R u21 Z1096 21)⟩,⟨(R u101 Z1899 101),Z5381,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6426 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3618,(R Z7089 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z3858,(R (R Z7221 u74 74) u83 83),Z247⟩,⟨Z1405,Z4547,Z1405,Z1405⟩,⟨Z2144,Z5636,Z2144,Z2144⟩,⟨(R Z3046 u115 115),(R Z6757 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z471,Z4050,Z7363,Z471⟩,⟨(R u32 Z1573 32),Z4726,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),Z5956,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,Z6868,Z3211,Z3211⟩⟩,⟨⟨Z775,Z4234,(R (R (R Z7490 u82 82) u83 83) u89 89),Z775⟩,⟨(R Z1761 u97 97),Z5089,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2430 112),(R (R Z6234 u13 13) u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,Z7016,Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1160 21),Z4387,(R Z7695 u89 89),(R u21 Z1160 21)⟩,⟨(R Z1948 u37 37),Z5440,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2749,Z6546,Z2749,Z2749⟩,⟨Z3654,(R Z7121 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z294,Z3877,(R Z7255 u74 74),Z294⟩,⟨(R u32 Z1432 32),Z4594,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2184 u74 74),Z5706,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3087,(R (R (R Z6779 u13 13) u77 77) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z542,Z4094,(R (R (R Z7402 u13 13) u77 77) u82 82),Z542⟩,⟨(R u96 Z1605 96),Z4802,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2301,Z6008,Z2301,Z2301⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6904 u74 74) u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4275,(R Z7525 u82 82),(R (R Z958 u17 17) u51 51)⟩,⟨Z1820,Z5202,Z1820,Z1820⟩,⟨(R u112 Z2473 112),(R (R Z6314 u13 13) u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3493,(R Z7046 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1212 32),Z4422,Z7735,(R u32 Z1212 32)⟩,⟨(R u101 Z2014 101),Z5464,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u55 Z2841 55),Z6600,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3708,Z7152,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3769,(R Z7185 u74 74),(R u65 Z68 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4482,Z7781,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5524,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6717 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z3974,(R (R Z7304 u13 13) u77 77),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4647,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2218,Z5759,Z2218,Z2218⟩,⟨Z3134,(R (R Z6807 u83 83) u89 89),Z3134,Z3134⟩⟩,⟨⟨(R Z612 u74 74),Z4147,(R (R (R Z7441 u13 13) u77 77) u89 89),(R Z612 u74 74)⟩,⟨(R u96 Z1653 96),Z4906,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),(R Z6118 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,(R (R Z6945 u13 13) u77 77),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4330,(R Z7566 u82 82),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1857,Z5308,Z1857,Z1857⟩,⟨(R u113 Z2519 113),(R Z6378 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3560,(R (R Z7073 u13 13) u77 77),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3827,(R (R Z7205 u74 74) u82 82),(R Z188 u67 67)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4523,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2119,Z5585,Z2119,Z2119⟩,⟨Z3006,Z6742,Z3006,Z3006⟩⟩,⟨⟨Z385,Z4022,(R Z7330 u83 83),Z385⟩,⟨(R u96 Z1546 96),Z4698,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2237,Z5848,Z2237,Z2237⟩,⟨Z3180,Z6845,Z3180,Z3180⟩⟩,⟨⟨(R Z745 u13 13),Z4198,(R (R Z7468 u13 13) u77 77),(R Z745 u13 13)⟩,⟨Z1749,Z4985,Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R (R Z6180 u74 74) u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3412,(R (R Z6987 u89 89) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u21 Z1105 21),Z4362,(R Z7603 u83 83),(R u21 Z1105 21)⟩,⟨(R u101 Z1906 101),Z5421,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2670,(R Z6498 u89 89),Z2670,Z2670⟩,⟨Z3633,(R Z7094 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z262,Z3862,(R (R Z7238 u74 74) u89 89),Z262⟩,⟨(R (R Z1410 u83 83) u89 89),Z4558,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2157,Z5661,Z2157,Z2157⟩,⟨(R Z3051 u115 115),(R Z6762 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4063,Z7369,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1577 32),Z4736,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),(R (R Z5970 u13 13) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,(R Z6875 u118 118),Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4246,(R (R Z7495 u82 82) u83 83),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5100,Z1770,Z1770⟩,⟨(R u112 Z2434 112),Z6287,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3455,(R Z7022 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u55 Z1167 55),Z4395,(R Z7702 u89 89),(R u55 Z1167 55)⟩,⟨(R u101 Z1955 101),Z5449,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6558,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3672,(R Z7127 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z298,Z3881,(R Z7263 u74 74),Z298⟩,⟨(R u96 Z1446 96),Z4607,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2188 u74 74),Z5715,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3094,(R (R Z6784 u13 13) u77 77),Z3094,Z3094⟩⟩,⟨⟨Z551,Z4106,(R (R (R Z7408 u13 13) u77 77) u82 82),Z551⟩,⟨Z1624,Z4808,Z1624,Z1624⟩,⟨(R (R Z2319 u13 13) u37 37),Z6022,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6912 u74 74) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4290,(R Z7530 u82 82),Z989⟩,⟨Z1834,Z5225,Z1834,Z1834⟩,⟨(R u112 Z2477 112),(R (R Z6324 u13 13) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,(R Z7052 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u32 Z1219 32),Z4434,Z7740,(R u32 Z1219 32)⟩,⟨(R Z2028 u119 119),Z5470,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6644,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3719,Z7157,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3793,(R (R (R (R Z7189 u13 13) u74 74) u77 77) u83 83),Z159⟩,⟨Z1315,Z4494,(R Z7788 u118 118),Z1315⟩,⟨(R u112 Z2074 112),Z5534,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,Z6722,Z2988,Z2988⟩⟩,⟨⟨Z354,Z3990,(R (R Z7309 u82 82) u89 89),Z354⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4659,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2225,Z5788,Z2225,Z2225⟩,⟨Z3141,(R Z6812 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R Z617 u74 74),Z4158,(R (R Z7446 u13 13) u77 77),(R Z617 u74 74)⟩,⟨(R u96 Z1657 96),Z4935,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),Z6134,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,(R Z6952 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u21 Z1045 21),Z4338,(R (R Z7582 u83 83) u89 89),(R u21 Z1045 21)⟩,⟨Z1863,Z5314,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z6393 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,(R (R Z7079 u13 13) u77 77),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3831,(R (R (R Z7210 u74 74) u82 82) u118 118),(R Z192 u67 67)⟩,⟨Z1372,Z4531,Z1372,Z1372⟩,⟨(R Z2130 u97 97),Z5592,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6747,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z398,Z4031,(R Z7347 u89 89),Z398⟩,⟨(R u96 Z1556 96),Z4707,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2241,Z5862,Z2241,Z2241⟩,⟨Z3190,(R Z6851 u118 118),Z3190,Z3190⟩⟩,⟨⟨Z749,Z4210,(R (R Z7473 u13 13) u77 77),Z749⟩,⟨Z1753,Z5008,Z1753,Z1753⟩,⟨(R u48 Z2406 48),(R Z6208 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,Z6995,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4370,(R Z7620 u83 83),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5432,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2674,(R Z6524 u89 89),Z2674,Z2674⟩,⟨Z3641,(R Z7100 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z283,Z3868,(R (R (R Z7243 u74 74) u89 89) u118 118),Z283⟩,⟨(R u32 Z1418 32),Z4574,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,Z5681,Z2164,Z2164⟩,⟨Z3074,(R Z6768 u89 89),Z3074,Z3074⟩⟩,⟨⟨Z518,Z4071,Z7381,Z518⟩,⟨(R u32 Z1581 32),Z4758,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R Z5986 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3258 u119 119),(R Z6888 u83 83),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4254,(R (R Z7513 u82 82) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5146,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2456 48),(R (R (R Z6295 u13 13) u77 77) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3462,Z7036,Z3462,Z3462⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4406,(R Z7715 u89 89),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1968,Z5455,Z1968,Z1968⟩,⟨(R u55 Z2796 55),Z6573,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3684,(R Z7132 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z309,Z3885,(R Z7275 u74 74),Z309⟩,⟨(R u96 Z1456 96),Z4618,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2199,Z5727,Z2199,Z2199⟩,⟨Z3103,(R (R Z6790 u13 13) u77 77),Z3103,Z3103⟩⟩,⟨⟨(R Z562 u67 67),Z4114,(R (R (R Z7413 u13 13) u77 77) u83 83),(R Z562 u67 67)⟩,⟨(R u32 Z1640 32),Z4812,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u101 Z2332 101),(R (R Z6042 u13 13) u77 77),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3320,(R Z6921 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z993,Z4302,(R Z7536 u82 82),Z993⟩,⟨Z1842,Z5248,Z1842,Z1842⟩,⟨(R u112 Z2481 112),(R (R (R Z6332 u13 13) u77 77) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,Z7058,Z3506,Z3506⟩⟩,⟨⟨(R u96 Z1235 96),Z4446,Z7752,(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5487,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),Z6664,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3739,(R Z7164 u118 118),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41927 ok41927)
