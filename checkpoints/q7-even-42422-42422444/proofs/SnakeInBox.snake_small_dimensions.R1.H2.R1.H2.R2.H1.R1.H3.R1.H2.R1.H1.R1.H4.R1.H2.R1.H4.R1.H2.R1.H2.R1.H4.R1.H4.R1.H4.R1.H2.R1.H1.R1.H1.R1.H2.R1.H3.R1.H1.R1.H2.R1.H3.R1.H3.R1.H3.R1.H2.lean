import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s44126 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 1026915284316102788) (lf 9371657643955939688476) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 21878194254) (lf 1157532865769537548) (lf 21878194254) (lf 21878194254)) (node (lf 1810649) (lf 7453232281387094294542) (lf 1810649) (lf 1810649))) (node (node (lf 5033271307) (lf 3359067) (lf 5033271307) (lf 5033271307)) (node (lf 1360121175547961382) (lf 9297978755151535980574) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6375989263) (lf 909818394999078950) (lf 6375989263) (lf 6375989263)) (node (lf 7584194609) (lf 7453232293481722200100) (lf 7584194609) (lf 7584194609))) (node (node (lf 82209907429036952849072140) (lf 878288799225069596) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 9298077842039919706156) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 9224002615577585745928) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131097) (lf 9002956974950468698186) (lf 8121131097) (lf 8121131097))) (node (node (lf 10404369013426366930954) (lf 7896125277042280857616) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228243487) (lf 9372026955618059157562) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 9076437672385918910476) (lf 122610245066907) (lf 122610245066907)) (lf 1056881))) (node (node (node (lf 9463472261) (lf 3195187) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531660455) (lf 7379535384781250838556) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1663051) (lf 1157516373229092878) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 9224281842053018107918) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745419407) (lf 7600977379558972555294) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 909834887673495620) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 9224281854147646013476) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14161240211) (lf 918844288233209928) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 8043618184630142189620) (lf 12416639145) (lf 12416639145)) (node (lf 122060287959250) (lf 693629116653715464) (lf 122060287959250) (lf 122060287959250)) (node (lf 13946306041455445885018) (lf 1126035154961088620) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 51129237069837) (lf 6420178589958019465240) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 9372026965513663807564) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 9076536751577721241612) (lf 8389369947) (lf 8389369947)) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 3522881) (lf 22541129293829) (lf 22541129293829)) (node (lf 101716168335525) (lf 8855419025868775440412) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 738675009941438490) (lf 120410416455883) (lf 120410416455883)) (node (lf 197920146653224) (lf 9002749782979330211866) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 25839664226315) (lf 3539313) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879686289) (lf 9298239963929923944478) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 1098989370558283850) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040563618382004) (lf 9224254833649393369126) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954862087519273106) (lf 6862891436130552741904) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11585104751533025091610) (lf 9371864823832450269238) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 9002758780282980319240) (lf 14564384969) (lf 14564384969)) (lf 68727732084829)) (node (node (lf 6375596059) (lf 7379517368183718068248) (lf 6375596059) (lf 6375596059)) (node (lf 2105529) (lf 9298276037806919712880) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 909804097791148044) (lf 14832738461) (lf 14832738461)) (lf 3244303))) (node (node (node (lf 110511187370119) (lf 3260747) (lf 110511187370119) (lf 110511187370119)) (node (lf 1523884) (lf 7527055295275178770462) (lf 1523884) (lf 1523884)) (node (lf 114912724082829) (lf 747687706754334756) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148749316948012) (lf 7748542322750639390746) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 9371864816135868874792) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327135158341) (lf 141303753916524) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310421719) (lf 7748542345840383574084) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14564139161) (lf 7379454313390888255504) (lf 14564139161) (lf 14564139161)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 9076743914961557405704) (lf 52232909905947) (lf 52232909905947)) (lf 14093889002893577470014)) (node (node (lf 1319069) (lf 9372080980121890029592) (lf 1319069) (lf 1319069)) (node (lf 1459212463857246212) (lf 909815644542287880) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587351) (lf 7231817309306648477710) (lf 17114587351) (lf 17114587351)) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 6862972507520915324956) (lf 30239724216359) (lf 30239724216359)) (node (lf 663625) (lf 88520082161676) (lf 663625) (lf 663625)) (node (lf 1777873) (lf 9076545759876487626766) (lf 1777873) (lf 1777873))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 11879702671) (lf 7822257243650597011486) (lf 11879702671) (lf 11879702671)) (node (lf 14027448463) (lf 945847192018108454) (lf 14027448463) (lf 14027448463)) (node (lf 16577896691) (lf 9076545771971115532324) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015053) (lf 878300893987373086) (lf 97316511015053) (lf 97316511015053)) (node (lf 135252682408119) (lf 9372062976718496792620) (lf 135252682408119) (lf 135252682408119)) (node (lf 1761367) (lf 7231763262812585050120) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 1107996566927278154) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120409073885339) (lf 8043708236831480463376) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 9371864833728054919240) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 7231817308207136849932) (lf 138003407855819) (lf 138003407855819)) (lf 2105585))) (node (node (node (lf 1155205) (lf 3326259) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 8855274910680699322396) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 1157532865903755278) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369543845) (lf 9224317870850037137422) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703087) (lf 8043708244528061857822) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 107762944933956) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 9224317882944665042980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990675) (lf 1144026468625399884) (lf 12147990675) (lf 12147990675)) (node (lf 12416622745) (lf 9298086853637220974644) (lf 12416622745) (lf 12416622745)) (node (lf 135254830145746) (lf 6125057697579801018376) (lf 135254830145746) (lf 135254830145746)) (lf 140204713140411)) (node (node (lf 10478164998020239958028) (lf 7600770210677578252312) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788214909369626001440) (lf 9150666037728258162766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 7748380185467472363532) (lf 6241820701) (lf 6241820701)) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 9372026939125384740892) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860593516738) (lf 882794047985975322) (lf 119860593516738) (lf 119860593516738)) (node (lf 1630370142566047818) (lf 7453232287984164061210) (lf 1630370142566047818) (lf 1630370142566047818))) (node (node (lf 43433863553039) (lf 3211639) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 7379472340983537303592) (lf 16174686353) (lf 16174686353)) (node (lf 133605361377491) (lf 1126010968322555978) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 9076707902657212792870) (lf 2023543) (lf 2023543))) (node (node (lf 3691241497) (lf 8043483056850111528976) (lf 3691241497) (lf 3691241497)) (node (lf 16845889723) (lf 8043744286519220420662) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 7748515291257270468616) (lf 16711885013) (lf 16711885013)) (lf 114852675792889672658419772)) (node (node (lf 105014032031887) (lf 7527109335172172431384) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445588753034933305504) (lf 88520216551438) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 945832894810177548) (lf 8523604059) (lf 8523604059)) (lf 3440913))) (node (node (node (lf 92919001391241) (lf 3359055) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 8855220868584682405918) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 909817289648668705) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174932143) (lf 9224281848650087874586) (lf 16174932143) (lf 16174932143))) (node (node (lf 113810124955783) (lf 3391869) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058213) (lf 9298086847040151207976) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 1126035157578367094) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805189939383) (lf 9224281871739832057924) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 17044376608779) (lf 7527055287578597376016) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1125974681821478920) (lf 50033349713947) (lf 50033349713947)) (lf 17114816759)) (node (node (lf 29140078370853) (lf 6641539521041959993372) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 141296371859464) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 9002704740385986658318) (lf 17114587295) (lf 17114587295)) (lf 3244315)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 161631833538599) (lf 8043591149838238384156) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455598217) (lf 1107974028415385612) (lf 114912455598217) (lf 114912455598217)) (node (lf 1712289) (lf 882783599538503694) (lf 1712289) (lf 1712289))) (node (node (lf 42332338626565) (lf 3490145) (lf 42332338626565) (lf 42332338626565)) (node (lf 12819226791) (lf 9150422816960100646942) (lf 12819226791) (lf 12819226791)) (node (lf 14966972559) (lf 141298385125414) (lf 14966972559) (lf 14966972559)) (node (lf 16577880275) (lf 882795694166409252) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316510998665) (lf 1080971123556745246) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 9297996778346138517550) (lf 3825655833) (lf 3825655833)) (node (lf 712787) (lf 9002650693891923230728) (lf 712787) (lf 712787)) (node (lf 1153058410180837560) (lf 9224480033421971603530) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120409073868947) (lf 5829873772398985314328) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292319) (lf 9298239987019668127816) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 9002704739286475030540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847))) (node (node (node (lf 1613957) (lf 3506491) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 8043681221830785957916) (lf 3825541159) (lf 3825541159)) (node (lf 50033081278475) (lf 88520216379406) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781927) (lf 9076897040647423164430) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523460) (lf 3244397) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288670225) (lf 8043744273325080887326) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 1107993268392067105) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205973) (lf 9076897052742051069988) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295474329) (lf 1144052856904466556) (lf 14295474329) (lf 14295474329)) (node (lf 16711622809) (lf 7896044233139708969014) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 738665112927502344) (lf 5973401625) (lf 5973401625)) (lf 138005018534075)) (node (node (lf 103914386186381) (lf 9150296712871999160344) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564833) (lf 9372081013107238862932) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 9224119711366920847372) (lf 14832853205) (lf 14832853205)) (lf 3383707))) (node (node (node (lf 9740061028098951421956) (lf 3211591) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 792726454291169416) (lf 7895963155152276619294) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 1157540563290570778) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 9076545766473557393434) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863667727) (lf 3342711) (lf 43433863667727) (lf 43433863667727)) (node (lf 20535787572) (lf 9150404808059149271080) (lf 20535787572) (lf 20535787572)) (node (lf 8929188018558074372242) (lf 1098993768604794962) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 9076743931454231822374) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 152835740385304) (lf 7379409277394614468624) (lf 152835740385304) (lf 152835740385304)) (node (lf 4094124061) (lf 9371909859828724056118) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 9224254817156718952456) (lf 16711884953) (lf 16711884953)) (lf 139105067245789)) (node (node (lf 999903581619609754) (lf 7896125281440327368728) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1613893) (lf 725156514947497992) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 1098955282677858316) (lf 6376054815) (lf 6376054815)) (lf 3211543))) (node (node (node (lf 6198790635083801870468) (lf 3195219) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686285) (lf 6863008537417445982238) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989769868) (lf 945846092506480676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114456239) (lf 9224317877447106904090) (lf 17114456239) (lf 17114456239))) (node (node (lf 927837190414786694) (lf 3539325) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1499191) (lf 9298275998224501112872) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 6051162634893771505672) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 9224317900536851087428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50029725442059) (lf 7527091316375616405520) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091037) (lf 8043735281518988918842) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 5682236762817187397644) (lf 121510733439179) (lf 121510733439179)) (lf 17114783967)) (node (node (lf 1315079681179164676) (lf 7526983236581629083676) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 7822338331541218279556) (lf 1125988426656464904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761937) (lf 7231862345302922264590) (lf 761937) (lf 761937)) (lf 3375389)))) (node (node (node (node (lf 2483134469) (lf 3359023) (lf 2483134469) (lf 2483134469)) (node (lf 127004935774343) (lf 7527091322972686172188) (lf 127004935774343) (lf 127004935774343)) (node (lf 114362699776136) (lf 738678859104550926) (lf 114362699776136) (lf 114362699776136)) (node (lf 1990885) (lf 7748542316153569624078) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932933) (lf 3195235) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564847) (lf 8043681222930297585694) (lf 1564847) (lf 1564847)) (node (lf 5436465169) (lf 1157560355305472038) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 7748542328248197529636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 918841538581725238) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 8043708253324154880046) (lf 3825541145) (lf 3825541145)) (node (lf 974935) (lf 6125012661583527231496) (lf 974935) (lf 974935)) (node (lf 68727731871803) (lf 9076897078030818508882) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983818403986) (lf 7526974227183351070744) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325151) (lf 7896134317226884448332) (lf 17114325151) (lf 17114325151)) (node (lf 9224362949183415074970) (lf 7231862344203410636812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 3288670217) (lf 9371864809538799108124) (lf 3288670217) (lf 3288670217)) (node (lf 12175256455500821782538) (lf 1157560353694859278) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8120770601) (lf 7231862351899992031258) (lf 8120770601) (lf 8120770601))) (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702697) (lf 9150566932148176764958) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 945866977925742625) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 7748515307749944885286) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295474309) (lf 7526956208386795044880) (lf 14295474309) (lf 14295474309)) (node (lf 67624059232283) (lf 8855337975369133785142) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 7231871349203642138632) (lf 8120901705) (lf 8120901705)) (lf 1135045111048782010)) (node (node (lf 8117414157133615939724) (lf 7527028270378879615000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 9372081014206750490710) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 9002893890470824935436) (lf 14832804045) (lf 14832804045)) (lf 3326217))) (node (node (node (lf 84122371432583) (lf 3342663) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550791341) (lf 7895981169550786134046) (lf 12550791341) (lf 12550791341)) (node (lf 44535388872717) (lf 1107974029354909722) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 882790196608270362) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105864873598986) (lf 3473785) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7852204085) (lf 8855274917277769089064) (lf 7852204085) (lf 7852204085)) (node (lf 48933972369477) (lf 1157560358258262098) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537855774774) (lf 1125991174495895590) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1253401) (lf 8043492064049366286352) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 9372026953419035902006) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278171) (lf 9076707886164538376200) (lf 51133398278171) (lf 51133398278171)) (lf 1153060609606779068)) (node (node (lf 270365) (lf 7896134288639582126104) (lf 270365) (lf 270365)) (node (lf 46734412128261) (lf 738678858701897736) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070927) (lf 9224470992137856385036) (lf 14967070927) (lf 14967070927)) (lf 3326231))) (node (node (node (lf 7379454317793767399558) (lf 3342675) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 7896026205547059920926) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1125990077601628196) (lf 5436465227) (lf 5436465227)) (node (lf 139654084542638) (lf 9076897047244492931098) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 450599) (lf 9371765739143089799212) (lf 450599) (lf 450599)) (node (lf 16443416787) (lf 7748263089678137262088) (lf 16443416787) (lf 16443416787)) (node (lf 8121147509) (lf 9076897070334237114436) (lf 8121147509) (lf 8121147509))) (node (node (lf 50031738740763) (lf 7527109330774125920272) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 9150566947541339553850) (lf 8523341883) (lf 8523341883)) (node (lf 121510733373595) (lf 7453124193896525578252) (lf 121510733373595) (lf 121510733373595)) (lf 2105473)) (node (node (lf 99517145063557) (lf 8043492070646436053020) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839118409) (lf 738678858970333196) (lf 5839118409) (lf 5839118409)) (node (lf 1827033) (lf 9002749776382260445198) (lf 1827033) (lf 1827033)) (lf 3490079))))) (node (node (node (node (node (lf 17314168836) (lf 3260709) (lf 17314168836) (lf 17314168836)) (node (lf 1026919682362613892) (lf 7379454319987958022172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 909815644810723340) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 7748380186566983991310) (lf 1810641) (lf 1810641))) (node (node (lf 1812062219) (lf 3391835) (lf 1812062219) (lf 1812062219)) (node (lf 1360121175547961358) (lf 7379535385880762466334) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12322848423588720623630) (lf 909818392851595302) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161132188794928) (lf 7748380198661611896868) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072136) (lf 878304192388087836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 9371864818334892130348) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 5682236760618164142088) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950812216) (lf 9076743951245441122378) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404369013426501148682) (lf 8043699229632225706000) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341871) (lf 9298276008120105762874) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 9224011624975863758860) (lf 138003676356811) (lf 138003676356811)) (lf 2105599))) (node (node (node (lf 1122437) (lf 3227955) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 7600896313666168111132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 50033081294923) (lf 882783596853862414) (lf 50033081294923) (lf 50033081294923)) (node (lf 133056343867586) (lf 945833994321805326) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 81000834017453136196747268) (lf 3178857) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288719405) (lf 7896125284738862252062) (lf 3288719405) (lf 3288719405)) (node (lf 101553901283135817486237712) (lf 909834885526011972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1675407239156768820) (lf 945846088949710884) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10537345171) (lf 954873085252239432) (lf 10537345171) (lf 10537345171)) (node (lf 12416639129) (lf 9297996781644673400884) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 9002704737087451774984) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946297033705294348346) (lf 9224480056511715786868) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10478164982626875817996) (lf 6862900447727854010392) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1056831) (lf 9298276018015710412876) (lf 1056831) (lf 1056831)) (node (lf 6241869853) (lf 9224110704167666089996) (lf 6241869853) (lf 6241869853)) (lf 3416479))) (node (node (node (lf 40133315338245) (lf 3547567) (lf 40133315338245) (lf 40133315338245)) (node (lf 92919941079177) (lf 9150566931048665137180) (lf 92919941079177) (lf 92919941079177)) (node (lf 981897982156300482) (lf 747682203089248282) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8255283307) (lf 9076536759274302636058) (lf 8255283307) (lf 8255283307))) (node (node (lf 43431850270731) (lf 3178869) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686381) (lf 9372026940224896368670) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 1157559258209747018) (lf 185823505596499) (lf 185823505596499)) (node (lf 9150688575524852891828) (lf 7748542329347709157414) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087250788484) (lf 7379400270195359711248) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12685107355) (lf 7896134305132256542774) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 9076545756577952743432) (lf 16711885015) (lf 16711885015)) (lf 68727732084797)) (node (node (lf 52228882915343) (lf 7527091320773662916632) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 9372063014101892137072) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 9002920912068589207564) (lf 16980353181) (lf 16980353181)) (lf 3293455))) (node (node (node (lf 110512261111943) (lf 3293515) (lf 110512261111943) (lf 110512261111943)) (node (lf 1523886) (lf 7600842271570151194654) (lf 1523886) (lf 1523886)) (node (lf 121509793849541) (lf 882795691481792545) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788191944845393964) (lf 909811794372542490) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 113810124972175) (lf 3244411) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622757) (lf 7896134297435675148328) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731908) (lf 137449758998636) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310421687) (lf 909834884116725828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119309428007049) (lf 7895963147455695224848) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107357) (lf 8855337977568157040698) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 9224317867551502254088) (lf 52232909840411) (lf 52232909840411)) (lf 115457138711704186634616894)) (node (node (lf 1319065) (lf 6198817663272125448220) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 945844441561317384) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 7453178238191565750286) (lf 14967038111) (lf 14967038111)) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 1324087980348211239) (lf 7379481341585722294300) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 729161) (lf 141296640294924) (lf 729161) (lf 729161)) (node (lf 2105561) (lf 9224119712466432475150) (lf 2105561) (lf 2105561))) (node (node (lf 15944059559947) (lf 3408225) (lf 15944059559947) (lf 15944059559947)) (node (lf 1450159) (lf 7896044219945569435678) (lf 1450159) (lf 1450159)) (node (lf 14966972619) (lf 945847189870624806) (lf 14966972619) (lf 14966972619)) (node (lf 16846332147) (lf 9224119724561060380708) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059469) (lf 878304192522305566) (lf 114908697059469) (lf 114908697059469)) (node (lf 135252279746726) (lf 9372080991117006307372) (lf 135252279746726) (lf 135252279746726)) (node (lf 5973401683) (lf 7453124191697502322696) (lf 5973401683) (lf 5973401683)) (node (lf 1153058410315284696) (lf 1126010965705195594) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 102815008776339) (lf 8043744265628499492880) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 8855365006862502707272) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 9150422815860589019164) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060747) (lf 909815644944941070) (lf 50032947060747) (lf 50032947060747)) (node (lf 134155788124324) (lf 1098956382189486094) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 112711552868493) (lf 3359083) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703017) (lf 8855364983772758523934) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 141300398391364) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028069) (lf 1098968476817391652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474323) (lf 1144031966183538774) (lf 14295474323) (lf 14295474323)) (node (lf 16711622837) (lf 9298140896832749518900) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 7231862342004387381256) (lf 1777753) (lf 1777753)) (lf 140204578857179)) (node (node (lf 10537361549) (lf 7895918115857467949080) (lf 10537361549) (lf 10537361549)) (node (lf 1564861) (lf 9372026966613175435342) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 747674511205515276) (lf 8389369933) (lf 8389369933)) (lf 3490053))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 9372080982320913285148) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 909811792090505242) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 7748380193164053757978) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 25840603750411) (lf 3252619) (lf 25840603750411) (lf 25840603750411)) (node (lf 3959873589) (lf 7379517376979811090472) (lf 3959873589) (lf 3959873589)) (node (lf 120410953375891) (lf 115459526328402) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511255) (lf 9224281855247157641254) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838725145) (lf 6346391609265000529936) (lf 5838725145) (lf 5838725145)) (node (lf 16845856923) (lf 8855401025763917086774) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 882780301003620360) (lf 14564368537) (lf 14564368537)) (lf 114852675792889672658288700)) (node (node (lf 122606218076303) (lf 8043618169236979400728) (lf 122606218076303) (lf 122606218076303)) (node (lf 1614019) (lf 88521021857818) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 9002956940865608237068) (lf 6376087583) (lf 6376087583)) (lf 3457297))) (node (node (node (lf 110511187435657) (lf 3440975) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 9150368773764572102686) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 990906280989769924) (lf 909817295487451172) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114652879) (lf 945840591391571994) (lf 17114652879) (lf 17114652879))) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443220149) (lf 9298140890235679752232) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771155) (lf 1157562559697469558) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957968363734) (lf 945863681135755332) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 32437673631771) (lf 8043564121643404345360) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 9150503897146556252218) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 9076897037348888281096) (lf 67626072694811) (lf 67626072694811)) (lf 140204578889919)) (node (node (lf 29139809902597) (lf 6715326497336932417564) (lf 29139809902597) (lf 29139809902597)) (node (lf 125908377247941) (lf 1157559253780561928) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371950412022486253726) (lf 9076491716680959082510) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277083)))) (node (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 9297969746852769595420) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502109321) (lf 1125988426924900364) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 9002893891570336563214) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419407) (lf 9297996769550045495326) (lf 11745419407) (lf 11745419407)) (node (lf 999913480378728590) (lf 1098969579348983846) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846315731) (lf 9002893903664964468772) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 981891932425502760) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639465) (lf 9371783754641110941742) (lf 3825639465) (lf 3825639465)) (node (lf 7986667603) (lf 9076437670186895654920) (lf 7986667603) (lf 7986667603)) (node (lf 2056315) (lf 1098993765584830546) (lf 2056315) (lf 2056315))) (node (node (lf 837756402579759250) (lf 6715317487938654404632) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325175) (lf 9372026963314640552008) (lf 17114325175) (lf 17114325175)) (node (lf 8191345281055680184474) (lf 9076491715581447454732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3522875) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 8043699236229295472668) (lf 2751782921) (lf 2751782921)) (node (lf 58829174300683) (lf 1098966829294845966) (lf 58829174300683) (lf 58829174300683)) (node (lf 8121098313) (lf 9224470993237368012814) (lf 8121098313) (lf 8121098313))) (node (node (lf 918820095555379332) (lf 3260781) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7583703081) (lf 9298122870339612098590) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 1107993269130674244) (lf 16174948553) (lf 16174948553)) (node (lf 136905641205941) (lf 9224471005331995918372) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295441541) (lf 5829855753602429288464) (lf 14295441541) (lf 14295441541)) (node (lf 9150418326558640242840) (lf 8043618185729653817398) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385289) (lf 9002749773083725561864) (lf 5973385289) (lf 5973385289)) (lf 1144052860663513306)) (node (node (lf 121506572230797) (lf 9297870665461944008728) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105535) (lf 9150666042126304673878) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 7453367388276404027404) (lf 14832853197) (lf 14832853197)) (lf 3178761))) (node (node (node (lf 9740205143287027277828) (lf 3227975) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 828755251310133384) (lf 8043537107742221467678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59929625469003) (lf 88521021685786) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792478765) (lf 9224119719063502241818) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448981879765196810) (lf 3408249) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 20535787574) (lf 9371765736944066543656) (lf 20535787574) (lf 20535787574)) (node (lf 8929206032956583854226) (lf 1098993766457311314) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1684415537923154006) (lf 9224317884044176670758) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 152837887868952) (lf 7526983229984559317008) (lf 152837887868952) (lf 152837887868952)) (node (lf 8389107771) (lf 9150566945342316298294) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 7748542312855034740744) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 139105067245757)) (node (node (lf 999903581619609742) (lf 8043699234030272217112) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 46734412161093) (lf 1157502079175065608) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 1107962482066817036) (lf 6375989279) (lf 6375989279)) (lf 3227927))) (node (node (node (lf 7379382255801213173892) (lf 3227987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 7379517371482252951582) (lf 12684992677) (lf 12684992677)) (node (lf 990904631520952460) (lf 90170758889508) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139654084739278) (lf 1098962979259252762) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 927837191354318991) (lf 3359103) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 466999) (lf 9372062974519473537064) (lf 466999) (lf 466999)) (node (lf 14832804051) (lf 6124949611188743929864) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957162926262) (lf 1098986069003436100) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738724379) (lf 7896026197850478526480) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 8043744288718243676218) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 6051171644292049518604) (lf 138003542139091) (lf 138003542139091)) (lf 17114783935)) (node (node (lf 1315079681447600132) (lf 7600770212876601507868) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8412634141899923931268) (lf 725157614727577612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1056857) (lf 7453223274187839537166) (lf 1056857) (lf 1056857)) (lf 3391773)))) (node (node (node (node (lf 4630618117) (lf 3440943) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 7896026204447548293148) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746287240) (lf 1157515273717448718) (lf 118760746287240) (lf 118760746287240)) (node (lf 1876163) (lf 909805197302775822) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3228003) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433743) (lf 8855337962174994251806) (lf 1433743) (lf 1433743)) (node (lf 5436448841) (lf 1125991177113255974) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 909817291930681380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 963877534855512118) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 9372026949020989390894) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 7231817306008113594376) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243630683) (lf 9224471030620763357266) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981886983952621714) (lf 7895909108658213191704) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9371806279240076607646) (lf 9371900864724097204300) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956382669815962) (lf 7453223273088327909388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293443))) (node (node (node (lf 91268995678343) (lf 3440961) (lf 91268995678343) (lf 91268995678343)) (node (lf 3825541129) (lf 8043708243428550230044) (lf 3825541129) (lf 3825541129)) (node (lf 12175328513094859710474) (lf 1125988427059118094) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 197920146980936) (lf 7453223280784909303834) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 7527046286980976582788) (lf 3457393) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 9298140884738121613342) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 945866983227408458) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 882796793678037030) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670941) (lf 7895891089861657165840) (lf 14295670941) (lf 14295670941)) (node (lf 8254906427) (lf 9150485880549023481910) (lf 8254906427) (lf 8254906427)) (node (lf 5973286937) (lf 7453232278088559411208) (lf 5973286937) (lf 5973286937)) (lf 1144052310303523002)) (node (node (lf 1302559) (lf 7527046284777389129752) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 9298239996915272777818) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 9076680866765797359628) (lf 16980353237) (lf 16980353237)) (lf 3178765))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 92918464454791) (lf 92918464454791)) (node (lf 12483674284) (lf 8043555122140730982430) (lf 12483674284) (lf 12483674284)) (node (lf 59928551661581) (lf 1157560354500165658) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 9002893898167406329882) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 3506553) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094074917) (lf 9150422822457658785832) (lf 4094074917) (lf 4094074917)) (node (lf 64327403610195) (lf 1126015366369067090) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204444672215) (lf 9076897053841562697766) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10330573028833030774792) (lf 8855148803294062952464) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107757) (lf 9298276005921082507318) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 9224281838754483224584) (lf 51133398212635) (lf 51133398212635)) (lf 1153060609204125884)) (node (node (lf 270361) (lf 8043744270026546003992) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 747686057956655112) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 9224479999337111142412) (lf 17114587355) (lf 17114587355)) (lf 3375385))) (node (node (node (lf 7379454317793767399556) (lf 3391829) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 8043600158137004769310) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465167) (lf 882796797234806822) (lf 5436465167) (lf 5436465167)) (node (lf 139653413453998) (lf 9224470999834437779482) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 7986405415) (lf 7527109346167288709164) (lf 7986405415) (lf 7986405415)) (node (lf 134704738771141) (lf 630578721870413832) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393817) (lf 9224471022924181962820) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50031738707979) (lf 8043618164838932889616) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309039) (lf 9298140900131284402234) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 7748272099076415275020) (lf 138003542139035) (lf 138003542139035)) (lf 1056895)) (node (node (lf 125906229469349) (lf 8855148809891132719132) (lf 125906229469349) (lf 125906229469349)) (node (lf 179226167328840) (lf 1157515273583230988) (lf 179226167328840) (lf 179226167328840)) (node (lf 1827025) (lf 9076536752677232869390) (lf 1827025) (lf 1827025)) (lf 3522847))))) (node (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049348) (lf 8043537106642709839900) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 598085) (lf 945844441829752844) (lf 598085) (lf 598085)) (node (lf 2105565) (lf 747675610717143054) (lf 2105565) (lf 2105565))) (node (node (lf 5033287691) (lf 3539291) (lf 5033287691) (lf 5033287691)) (node (lf 11142112670088899641358) (lf 7527109338470707314718) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448523) (lf 1157536166049300518) (lf 14027448523) (lf 14027448523)) (node (lf 16174948529) (lf 747687705345048612) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849055752) (lf 981891931620196380) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 104465954168998) (lf 9150548925446248644652) (lf 104465954168998) (lf 104465954168998)) (node (lf 16443416773) (lf 6051171642093026263048) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554777) (lf 9224317903835385970762) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008792731) (lf 9298077826646756917264) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 9372062984415078187066) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 6051225687487578062860) (lf 122610245001371) (lf 122610245001371)) (lf 2105597))) (node (node (node (lf 11074084997) (lf 3277107) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981128999046) (lf 7822257242551085383708) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 58829174317131) (lf 882794047180668942) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443547845) (lf 9002956941965119864846) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719401) (lf 8043699237328807100446) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 945863684692525124) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 9002956954059747770404) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12147957907) (lf 981894683016511560) (lf 12147957907) (lf 12147957907)) (node (lf 16711622839) (lf 7822338320538517733428) (lf 16711622839) (lf 16711622839)) (node (lf 135254427492562) (lf 9076491713382424199176) (lf 135254427492562) (lf 135254427492562)) (lf 13946306040904549089338)) (node (node (lf 10478164998020239958042) (lf 7379409281792660979736) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499761) (lf 9372062994310682837068) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 7231871351402665394188) (lf 6241820749) (lf 6241820749)) (lf 3424517))) (node (node (node (lf 22541666164741) (lf 3178821) (lf 22541666164741) (lf 22541666164741)) (node (lf 97318121824393) (lf 9298140883638609985564) (lf 97318121824393) (lf 97318121824393)) (node (lf 113263389532354) (lf 747686059164614682) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315742795) (lf 9224110711864247484442) (lf 7315742795) (lf 7315742795))) (node (node (lf 25840603766799) (lf 3277173) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 9298275992726942973982) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 1107996569813041226) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298262528114529304756) (lf 909818391442309158) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519223940) (lf 7526974222785304559632) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16845873339) (lf 9150512902146787754038) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 9224119709167897591816) (lf 14564384921) (lf 14564384921)) (lf 68727329366109)) (node (node (lf 4228112399) (lf 7600878297068635340824) (lf 4228112399) (lf 4228112399)) (node (lf 2105521) (lf 9372081028500401651824) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 9076707888363561631756) (lf 6376087639) (lf 6376087639)) (lf 3326223))) (node (node (node (lf 92918464454789) (lf 3342667) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 882795697723179044) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 9002920919765170602010) (lf 17114734799) (lf 17114734799))) (node (node (lf 113811198713999) (lf 3277179) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025317) (lf 8855364989270316662824) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230546) (lf 141304022384748) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 135805995245751) (lf 9002920942854914785348) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 972878685320454280) (lf 9297915697060171284496) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 9150485882748046737466) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 1098953083654602760) (lf 67626341195803) (lf 67626341195803)) (lf 14093889002893577273406)) (node (node (lf 1319057) (lf 6346391615862070296604) (lf 1319057) (lf 1319057)) (node (lf 125907840344261) (lf 1157540562082611208) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 7748326143371455447054) (lf 17114587343) (lf 17114587343)) (lf 3522841)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 161631296618535) (lf 8043564128240474112028) (lf 161631296618535) (lf 161631296618535)) (node (lf 598025) (lf 1098966829160628236) (lf 598025) (lf 598025)) (node (lf 1777825) (lf 7453367389375915655182) (lf 1777825) (lf 1777825))) (node (node (lf 42334217674763) (lf 3440993) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879702695) (lf 8043618172535514284062) (lf 11879702695) (lf 11879702695)) (node (lf 122609439694991) (lf 1157540564095877158) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662547) (lf 7453367401470543560740) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316511015049) (lf 963877533244899358) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107989974287311014) (lf 7896026214343152943150) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 729175) (lf 7748272096877392019464) (lf 729175) (lf 729175)) (node (lf 9445854497302812229816) (lf 9076897073632771997770) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407194820755) (lf 9372026932528314974224) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325179) (lf 9150512912042392404040) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855771) (lf 7748326142271943819276) (lf 138003407855771) (lf 138003407855771)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 9297996768450533867548) (lf 2751782949) (lf 2751782949)) (node (lf 58829040082955) (lf 1157536164438687758) (lf 58829040082955) (lf 58829040082955)) (node (lf 2023655) (lf 1107963581578444814) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 3178861) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 9150512888952648220702) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 1098986072023400516) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 1107975676206350372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295670931) (lf 1135026965952036954) (lf 14295670931) (lf 14295670931)) (node (lf 12416524441) (lf 9372026952319524274228) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 7453223270889304653832) (lf 5973401685) (lf 5973401685)) (lf 140204578857147)) (node (node (lf 12684861595) (lf 8043492068447412797464) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 9371909876321398472788) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 9002758782482003574796) (lf 6241755165) (lf 6241755165)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 3342661) (lf 40134926016521) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 6862945487022662680606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162635) (lf 909815645750247450) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722712141) (lf 747682207786909722) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 43432789794827) (lf 3277175) (lf 43432789794827) (lf 43432789794827)) (node (lf 168229171806260) (lf 7896026211044618059816) (lf 168229171806260) (lf 168229171806260)) (node (lf 8929206034056162730178) (lf 141301337915474) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511223) (lf 945847188461338662) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5838921753) (lf 6420178585559972954128) (lf 5838921753) (lf 5838921753)) (node (lf 1126004373065261210) (lf 9150548930943806783542) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 9002893888271801679880) (lf 16711885001) (lf 16711885001)) (lf 114852675792889672121417788)) (node (node (lf 855771900802187406) (lf 7527172385566955733016) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1663171) (lf 141301337702433) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 9076743917160580661260) (lf 6376054863) (lf 6376054863)) (lf 3490065))) (node (node (node (lf 110512261177481) (lf 3244369) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865974057410572) (lf 6862999530218191224862) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8117504253868195217548) (lf 909817293339967524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114652847) (lf 9002956948562189631514) (lf 17114652847) (lf 17114652847))) (node (node (lf 783713206245908614) (lf 3441021) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16443154597) (lf 9298239969427482083368) (lf 16443154597) (lf 16443154597)) (node (lf 14564368595) (lf 5239505895649074839560) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968363702) (lf 9002956971651933814852) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50029859676187) (lf 9297969740255699828752) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9298077849736501100602) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 9224470989938833129480) (lf 67626072629275) (lf 67626072629275)) (lf 17114816735)) (node (node (lf 1315079681447624741) (lf 6862900449926877265948) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 1107974028146950152) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 9224065669270903930894) (lf 778329) (lf 778329)) (lf 3293467)))) (node (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 6863008536317934354460) (lf 96218610196615) (lf 96218610196615)) (node (lf 118761216090308) (lf 725164211931660302) (lf 118761216090308) (lf 118761216090308)) (node (lf 2900074) (lf 9076680867865308987406) (lf 2900074) (lf 2900074))) (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433767) (lf 9371783745845017919518) (lf 1433767) (lf 1433767)) (node (lf 5436465229) (lf 1157559255793827878) (lf 5436465229) (lf 5436465229)) (node (lf 1126035163149394130) (lf 9076680879959936892964) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 6493974569610265067656) (lf 981891932693938220) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 9150485876150976970798) (lf 3825639449) (lf 3825639449)) (node (lf 7986733143) (lf 9224011622776840503304) (lf 7986733143) (lf 7986733143)) (node (lf 69827377979483) (lf 1108000964973789266) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981871590655615122) (lf 6862891440528599253016) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 9372062992111659581512) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675162) (lf 9224065668171392303116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 3288670245) (lf 9150503880653881835548) (lf 3288670245) (lf 3288670245)) (node (lf 58829979607051) (lf 1157559254183215118) (lf 58829979607051) (lf 58829979607051)) (node (lf 8121098281) (lf 9224480000436622770190) (lf 8121098281) (lf 8121098281))) (node (node (lf 918828891648401540) (lf 3309933) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703057) (lf 9371909846634584522782) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 1157560357318737988) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 9224480012531250675748) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295670937) (lf 6715299469142098378768) (lf 14295670937) (lf 14295670937)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 9076536749378697986056) (lf 8120901717) (lf 8120901717)) (lf 1144052860663513274)) (node (node (lf 12684861581) (lf 6715371531134182948888) (lf 12684861581) (lf 12684861581)) (node (lf 1548473) (lf 9372026971011221946454) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 7748515293456293724172) (lf 16980353243) (lf 16980353243)) (lf 3211529))) (node (node (node (lf 9740205152083120300036) (lf 3260743) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 828759099802173576) (lf 6862963501421172195358) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59928551710733) (lf 1098966830100152346) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564993069) (lf 7453367395972985421850) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961593097067841052682) (lf 3424633) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1482805) (lf 7379535391378320605224) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 1157559258746617938) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1684415537923153974) (lf 1098969576329019430) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 152837888065560) (lf 7600770206279531741200) (lf 152837888065560) (lf 152837888065560)) (node (lf 4094074909) (lf 9371927874227233570870) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 909801898767892488) (lf 1794139) (lf 1794139)) (lf 1153060609606975708)) (node (node (lf 1318945) (lf 9298077831044803428376) (lf 1318945) (lf 1318945)) (node (lf 42336097181701) (lf 725157614459142152) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523603999) (lf 1125976880844734476) (lf 8523603999) (lf 8523603999)) (lf 3277079))) (node (node (node (lf 7379454313395251101828) (lf 3277139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611185293) (lf 7527091324072197799966) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989720716) (lf 1157559255659610148) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139654084739246) (lf 1107970178648211482) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 927837191354310790) (lf 3383707) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 516151) (lf 9372080988917983051816) (lf 516151) (lf 516151)) (node (lf 134704470319301) (lf 7231754255613330292744) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372058511608756486326) (lf 1107993268392394820) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 32437673615371) (lf 9150404794865009737744) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341807) (lf 9150548933142830039098) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 6124958620587021942796) (lf 121510733439131) (lf 121510733439131)) (lf 140204310257855)) (node (node (lf 99517413531813) (lf 7822131141761518780444) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 1157503178955145228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194915959185433296928) (lf 7748371179367729233934) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440925)))) (node (node (node (node (lf 4630814725) (lf 3506479) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 8043600157037493141532) (lf 127005875364007) (lf 127005875364007)) (node (lf 118761216090248) (lf 747675606019481614) (lf 118761216090248) (lf 118761216090248)) (node (lf 1990887) (lf 9002920913168100835342) (lf 1990887) (lf 1990887))) (node (node (lf 80999653353768227677749252) (lf 3260771) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 9150485867354883948574) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 1157562554328760358) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 9002920925262728740900) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269907) (lf 981891933365026870) (lf 1269907) (lf 1269907)) (node (lf 8120639513) (lf 9372080992216517935150) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 7453178234893030866952) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 9224480037820018114642) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 8043483061248158040088) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 9298140910026889052236) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 7748371178268217606156) (lf 6241869909) (lf 6241869909)) (lf 3318163))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 8043735265026314502172) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12175328519691929477130) (lf 738675003700289562) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 197920146980904) (lf 7748371185964799000602) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 9371927861033094037534) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 111061479817290) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618513108) (lf 9002893904764476096550) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 810733705035399300) (lf 5829873768000938803216) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 67624193450011) (lf 9371846809433940754486) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 7748380183268449107976) (lf 8120901657) (lf 8120901657)) (lf 2072701)) (node (node (lf 2080595983) (lf 7527055291976643887128) (lf 2080595983) (lf 2080595983)) (node (lf 1515697) (lf 9372026973210245202010) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 9224254819355742208012) (lf 14832803997) (lf 14832803997)) (lf 3244301))) (node (node (node (lf 110510650499207) (lf 3195211) (lf 110510650499207) (lf 110510650499207)) (node (lf 12483674284) (lf 6862972508620426952734) (lf 12483674284) (lf 12483674284)) (node (lf 100344827939109294114947084) (lf 1125988427864424474) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 9076680874462378754074) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 3539321) (lf 96216999387271) (lf 96216999387271)) (node (lf 7852236853) (lf 7600959370658021179432) (lf 7852236853) (lf 7852236853)) (node (lf 51132995625029) (lf 141303619682412) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672183) (lf 9224471006431507546150) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416393353) (lf 9297870661063897497616) (lf 12416393353) (lf 12416393353)) (node (lf 8389107741) (lf 9372062982216054931510) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 945830695786921992) (lf 67626206978075) (lf 67626206978075)) (lf 2089087)) (node (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 1459208065542299652) (lf 882794046778015752) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070879) (lf 6051225688587089690638) (lf 14967070879) (lf 14967070879)) (lf 3408153))) (node (node (node (lf 1006739467) (lf 3424597) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 8855256897381701435422) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1157532867514368038) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 9224480007033692536858) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 963877532842246168) (lf 44533509398537) (lf 44533509398537)) (node (lf 974903) (lf 8043618180232095678508) (lf 974903) (lf 974903)) (node (lf 14564368581) (lf 9002641686692668473352) (lf 14564368581) (lf 14564368581)) (node (lf 8121147481) (lf 9224480030123436720196) (lf 8121147481) (lf 8121147481))) (node (node (lf 10404224882845128286218) (lf 9150485859658302554128) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228309023) (lf 9371927876426256826426) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 639588120148426764) (lf 122610245066955) (lf 122610245066955)) (lf 1056893)) (node (node (lf 125906229502117) (lf 9150296715071022415900) (lf 125906229502117) (lf 125906229502117)) (node (lf 21878128712) (lf 747686058225090572) (lf 21878128712) (lf 21878128712)) (node (lf 2105567) (lf 9224110705267177717774) (lf 2105567) (lf 2105567)) (lf 3178789))))) (node (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 1157540562351046668) (lf 4899512329) (lf 4899512329)) (node (lf 1810593) (lf 9002758783581515202574) (lf 1810593) (lf 1810593))) (node (node (lf 5033385995) (lf 3318163) (lf 5033385995) (lf 5033385995)) (node (lf 11879702695) (lf 7600896314765679738910) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300559) (lf 945847186716147745) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663295664) (lf 9002758795676143108132) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 79724190736521) (lf 878294296917508126) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 9372026947921477763116) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834406084) (lf 6124958618387998687240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 1098989367538319434) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407060603027) (lf 9371864802941729341456) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 9372080998813587701818) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 6125012663782550487052) (lf 138003676356763) (lf 138003676356763)) (lf 2105593))) (node (node (node (lf 13221568645) (lf 3309875) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 8043618171436002656284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 43435877294091) (lf 882783600947789838) (lf 43435877294091) (lf 43435877294091)) (node (lf 16443547813) (lf 9076743918260092289038) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 9371864810638310735902) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 1157540566109143108) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 9076743930354720194596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295441555) (lf 981896882039767116) (lf 14295441555) (lf 14295441555)) (node (lf 12416622761) (lf 9371864822732938641460) (lf 12416622761) (lf 12416622761)) (node (lf 135254830153943) (lf 9224065665972369047560) (lf 135254830153943) (lf 135254830153943)) (lf 140204713140467)) (node (node (lf 85837127663781805736280076) (lf 7526983234382605828120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056829) (lf 9372081008709192351820) (lf 1056829) (lf 1056829)) (node (lf 8389369941) (lf 7453232280287582666764) (lf 8389369941) (lf 8389369941)) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (node (lf 101716168335497) (lf 9371927859933582409756) (lf 101716168335497) (lf 101716168335497)) (node (lf 119860459299010) (lf 1157516374034399258) (lf 119860459299010) (lf 119860459299010)) (node (lf 8255266891) (lf 7231871359099246788634) (lf 8255266891) (lf 8255266891))) (node (node (lf 43432789811215) (lf 3309941) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 9372080983420424912926) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 1157560357721391178) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040562678857908) (lf 9002920926362240368678) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087519273092) (lf 7895909104260166680592) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12819325083) (lf 9371900852629469298742) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 7453367386077380771848) (lf 14564368585) (lf 14564368585)) (lf 68727329366077)) (node (node (lf 86441664369572614550798350) (lf 9371765728147973521432) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9372081032898448162936) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 9224281840953506480140) (lf 6376087631) (lf 6376087631)) (lf 3408145))) (node (node (node (lf 110512261111941) (lf 3457357) (lf 110512261111941) (lf 110512261111941)) (node (lf 59927477723173) (lf 8043564129339985739806) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793849485) (lf 882795695575695396) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734767) (lf 9076707896060143026202) (lf 17114734767) (lf 17114734767))) (node (node (lf 96217938911367) (lf 3309947) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443187381) (lf 9150512894450206359592) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230532) (lf 1157560360539963508) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310192311) (lf 9076707919149887209540) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 7527046280379342618640) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9371846811632964010042) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1107960283043561480) (lf 67626072694859) (lf 67626072694859)) (lf 14093889002893308837950)) (node (node (lf 1351717) (lf 6420178592157042720796) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 88519813726216) (lf 125908377215173) (lf 125908377215173)) (node (lf 14966972575) (lf 693632415188598798) (lf 14966972575) (lf 14966972575)) (lf 3195163)))) (node (node (node (node (lf 106662426886276) (lf 3260711) (lf 106662426886276) (lf 106662426886276)) (node (lf 161631833489447) (lf 6862999529118679597084) (lf 161631833489447) (lf 161631833489447)) (node (lf 4899512329) (lf 1157559254048997388) (lf 4899512329) (lf 4899512329)) (node (lf 2105553) (lf 7748515294555805351950) (lf 2105553) (lf 2105553))) (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879702671) (lf 8855274911780210950174) (lf 11879702671) (lf 11879702671)) (node (lf 13893197967) (lf 91270270517286) (lf 13893197967) (lf 13893197967)) (node (lf 16846348531) (lf 7748515306650433257508) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697059465) (lf 981891931754414110) (lf 114908697059465) (lf 114908697059465)) (node (lf 135252682399910) (lf 8043618181331607306286) (lf 135252682399910) (lf 135252682399910)) (node (lf 7986667603) (lf 639585921125171208) (lf 7986667603) (lf 7986667603)) (node (lf 1153058410315055288) (lf 9224471026222716846154) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120409073901723) (lf 9372080975723843518480) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 9371909869724328706120) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 693631315676971020) (lf 138003407790235) (lf 138003407790235)) (lf 3195139))) (node (node (node (lf 1351813) (lf 3359035) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 9371783744745506291740) (lf 3288670247) (lf 3288670247)) (node (lf 58829979639883) (lf 945844441963970574) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892519) (lf 1125977980356362254) (lf 1892519) (lf 1892519))) (node (node (lf 112711552966797) (lf 3195245) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 8043735266125826129950) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 1157559257807093828) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 1125990074984267812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147990681) (lf 1144046259834699888) (lf 12147990681) (lf 12147990681)) (node (lf 16711622825) (lf 7379535399074901999670) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 7748371176069194350600) (lf 8120901719) (lf 8120901719)) (lf 140204578660539)) (node (node (lf 14832345243) (lf 8855148807692109463576) (lf 14832345243) (lf 14832345243)) (node (lf 1564849) (lf 9372026969911710318676) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 9076545758776975998988) (lf 8389369885) (lf 8389369885)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173604) (lf 7379454321087469649950) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 59928551710789) (lf 945844442769276954) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712109) (lf 9002758790178584969242) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 43433863536651) (lf 3309943) (lf 43433863536651) (lf 43433863536651)) (node (lf 20535754804) (lf 8855256902879259574312) (lf 20535754804) (lf 20535754804)) (node (lf 8043744303020015894674) (lf 1098993765584617505) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440148023) (lf 9002956955159259398182) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838921759) (lf 6862900443329807499280) (lf 5838921759) (lf 5838921759)) (node (lf 4094124085) (lf 9298122883533751631926) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 9076680864566774104072) (lf 14564270233) (lf 14564270233)) (lf 114852675792886373586534460)) (node (node (lf 999887088878043278) (lf 7896107267041817853976) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1728707) (lf 141303619682337) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 9224317869750525509644) (lf 8523604055) (lf 8523604055)) (lf 3522833))) (node (node (node (lf 110512261243017) (lf 3162451) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 8043591150937750011934) (lf 11879686309) (lf 11879686309)) (node (lf 936861435992506508) (lf 945846087204503585) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15503843503) (lf 9076743924857162055706) (lf 15503843503) (lf 15503843503))) (node (node (lf 927828394321764486) (lf 3506557) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098981675520925860) (lf 9372026945722454507560) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510330785989) (lf 5682227753418909384712) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372063017957968232630) (lf 9076743947946906239044) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 32437539397643) (lf 7379517363785671557136) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091053) (lf 9371864826031473524794) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 9224479997138087886856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114816703)) (node (node (lf 1315075283132653572) (lf 7379409283991684235292) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8412670172896167502018) (lf 1157560353292206088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761945) (lf 6125057700878335901710) (lf 761945) (lf 761945)) (lf 3326235)))) (node (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 7379517370382741323804) (lf 127005338443943) (lf 127005338443943)) (node (lf 972891882211803272) (lf 738668406630522894) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1892581) (lf 9224254820455253835790) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3162467) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226767) (lf 7896107270340352737310) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 1107976778603741222) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 9224254832549881741348) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 981891933230809140) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 9371864819434403758126) (lf 8120639541) (lf 8120639541)) (node (lf 778327) (lf 6051225685288554807304) (lf 778327) (lf 778327)) (node (lf 69827377979451) (lf 1126015363751706706) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952629915) (lf 7379400274593406222360) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 9372081006510169096264) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 6125057699778824273932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3375425) (lf 11208302727) (lf 11208302727)) (node (lf 2751766537) (lf 9298077833243826683932) (lf 2751766537) (lf 2751766537)) (node (lf 12175328519692063703115) (lf 1107974028549603342) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7583899689) (lf 6125057707475405668378) (lf 7583899689) (lf 7583899689))) (node (node (lf 918828892453732493) (lf 3342701) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702701) (lf 8855419026968287068190) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 1126007669787672644) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461525) (lf 7453367402570055188518) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147990661) (lf 7379382255796850196496) (lf 12147990661) (lf 12147990661)) (node (lf 4094124059) (lf 7896107283534492270646) (lf 4094124059) (lf 4094124059)) (node (lf 5973385241) (lf 9224110701968642834440) (lf 5973385241) (lf 5973385241)) (lf 1144052860663316666)) (node (node (lf 14832345229) (lf 7379454317788934766616) (lf 14832345229) (lf 14832345229)) (node (lf 1548465) (lf 9298276023513268551766) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 882782500026875916) (lf 14832853149) (lf 14832853149)) (lf 3293449))) (node (node (node (lf 9740205152083657170948) (lf 3293511) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 828759099802157192) (lf 7527046288075924013086) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 59928820162629) (lf 1157559254988521498) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 7748515301152875118618) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593105863934074890) (lf 3449251) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825639461) (lf 8043618178033072422952) (lf 3825639461) (lf 3825639461)) (node (lf 1744981) (lf 1108000967859552338) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 1107976775717978150) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 152837888065566) (lf 7895918111459421437968) (lf 152837888065566) (lf 152837888065566)) (node (lf 8389107765) (lf 9150666024534118629430) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 9002920909869565952008) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606975676)) (node (node (lf 270367) (lf 9371864807339775852568) (lf 270367) (lf 270367)) (node (lf 46734143692805) (lf 725164211529007112) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967070935) (lf 9076897039547911536652) (lf 14967070935) (lf 14967070935)) (lf 3293463))) (node (node (node (lf 7379454317793297612932) (lf 3293523) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992653) (lf 7600878300367170224158) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1157560355171254308) (lf 1695823) (lf 1695823)) (node (lf 131956832059566) (lf 1125984577426128922) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 7986470967) (lf 7896026213243641315372) (lf 7986470967) (lf 7986470967)) (node (lf 14295916741) (lf 7453115184498247565320) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 1126007667170312260) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659787) (lf 9371765723749927010320) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341791) (lf 8855419042361449857082) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 7231763265011608305676) (lf 138003542139083) (lf 138003542139083)) (lf 9445881521099733975230)) (node (node (lf 125905692598437) (lf 7895918118056491204636) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 725164211797442572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827037) (lf 738668411462385678) (lf 1827037) (lf 1827037)) (lf 3490077)))) (node (node (node (node (lf 9592613182895642705925) (lf 3162419) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 819750800968704134) (lf 9371765730346996776988) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 972891882211803272) (lf 747686058359308302) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1892547) (lf 9076707889463073259534) (lf 1892547) (lf 1892547))) (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 9298059819944828796958) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 909834881834975265) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 9076707901557701165092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1728659) (lf 1144021519950659638) (lf 1728659) (lf 1728659)) (node (lf 12416639157) (lf 9371765743541136310324) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101266) (lf 7748326140072920563720) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 67627146502203) (lf 1126034055449444460) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 33537051025421) (lf 6198817661073102192664) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 9371927886321861476428) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 738667311950757900) (lf 6241869901) (lf 6241869901)) (lf 3326211))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318121824421) (lf 8043744272225569259548) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063694858) (lf 738678859909857306) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 197919609782312) (lf 738675008532152346) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 17043571204107) (lf 3506545) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879686313) (lf 9150666011339979096094) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 141300801044554) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040563618513076) (lf 9076680881059448520742) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954848893111255172) (lf 6715317483540607893520) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8254873627) (lf 7896125297933001785398) (lf 8254873627) (lf 8254873627)) (node (lf 14564384981) (lf 747672312182259720) (lf 14564384981) (lf 14564384981)) (lf 68727732084845)) (node (node (lf 4228112411) (lf 9297969744653746339864) (lf 4228112411) (lf 4228112411)) (node (lf 1515681) (lf 9372081016405773746266) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 7748542315054057996300) (lf 16980353229) (lf 16980353229)) (lf 3211535))) (node (node (node (lf 92919001325703) (lf 3244363) (lf 92919001325703) (lf 92919001325703)) (node (lf 1425580) (lf 7379481342685233922078) (lf 1425580) (lf 1425580)) (node (lf 114912724082885) (lf 747687708901818404) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788193594314408012) (lf 9224254827052323602458) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 113809185431687) (lf 3187075) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852171301) (lf 9371846801737359360040) (lf 7852171301) (lf 7852171301)) (node (lf 64327672045651) (lf 135250735710316) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775308983) (lf 9224480013630762303526) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14563877001) (lf 6715371526736136437776) (lf 14563877001) (lf 14563877001)) (node (lf 12685107381) (lf 9372080996614564446262) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 9002956938666584981512) (lf 52232909905995) (lf 52232909905995)) (lf 14093889002893577470046)) (node (node (lf 1319071) (lf 9372062965723380514840) (lf 1319071) (lf 1319071)) (node (lf 1459212463588810756) (lf 1157532865501102088) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038159) (lf 6125012664882062114830) (lf 14967038159) (lf 14967038159)) (lf 3424537))) (node (node (node (lf 1812045835) (lf 3539285) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 9150404802561591132190) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302214671) (lf 909818389160312865) (lf 5302214671) (lf 5302214671)) (node (lf 7584194641) (lf 7231871364596804927524) (lf 7584194641) (lf 7584194641))) (node (node (lf 82208726765350394861289480) (lf 981891931351760920) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7986405415) (lf 8043699245025388494892) (lf 7986405415) (lf 7986405415)) (node (lf 16443449557) (lf 9076428662987640897544) (lf 16443449557) (lf 16443449557)) (node (lf 8121147449) (lf 945866979670638666) (lf 8121147449) (lf 8121147449))) (node (node (lf 10404368998033204142090) (lf 7600977371862391160848) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341879) (lf 9150666026733141884986) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 9002650696090946486284) (lf 138003676356819) (lf 138003676356819)) (lf 1056889)) (node (node (lf 810742502202318980) (lf 9297870667660967264284) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 21878194248) (lf 882794047046451212) (lf 21878194248) (lf 21878194248)) (node (lf 1826977) (lf 7231871352502177021966) (lf 1826977) (lf 1826977)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p44126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c44b4b5196a21e0c48f860f0c16003c011803117d632bc20b840716792d4608f8b50a0df18141e383bb023a06e2836cf6b04f52d4666a87830c1617f4290851116a141ae1dd83b310160d3282fc69320bd41a6042843aa0cf130c43ac00310ea22e43cb50658c5a19ca831c7890f0a1e0c339861d0e69418602a88090f67237c3d9505f8f0a1e0c399858d1015204e4098fb79f6e0ffa82ec121001d416e3c185e50c25416646a883aa0af12b48015055a05206a2829c7830ce94146095800ea04b40942fa504f8bea4094273504583c24112826c3cf0a4141162db9044a09707841b18387079140d681a8592a09318a4101504784b202c2822c5d90c2540e61e584a70bb240fc81c86130882151c1fb46878f1212cc3434c0197fe30041e450438bfa17fc1e450418f121a1a81fc5b10b660fda81ec839075140ee28883faa073129c24950378882124a81ac4cf09a21a4c2cb5033823a064a818c67104bd40be1e583f4a03f407c1d4502d823a04f2377c6ef0c3a1bca815c7af11293df610983048fa33df43e848d58f4e2352814c5f50fe623ac44544e38b3a138a135c3a904d620e440bc8eb102d138e2e284e2a04f07842e080af0371138e29684bb0bea138c812c88b204723ac43d48918f5a22442fa48f38bea22243d888f30ecd40862fc8492a03f20dc80ec8f511e51f9e3f3901b91c21f4280ccea90ad23a8280bc8eb1055405634b82eea027060c43987e991961fa2808c50505dd403e0fa827a97f72fec5fc83c8a01b0e1c131500b87c6141a804c1e31fe2182c1e4500783520b843fa88d7105940163478622a0070f8c20b50018d16188a7ffc1f51ffb0d9c17741cd83be07327fdc5bf0eb53fe6171824104053fde09e8ff31edd3f461e58fd09feb18bc3114ff38a963fc20b2c1e30a9e05927f8c1e302c93fbe0ef838b03993fb642f88729fd703647f4cfe310a53f9e31686229fcb0f347ec480d81b220347f1c8cb0f813f861e684489fbf112c0594fdd8ed218b437a4fdb879e3f6601d800e9faf1da433d482f91ea20ba3b3c77b0ecd3f563be85af075206a441c8fd391d61fca7e8c4f709a5218600081830fd61e64430843e9f9f21cc7e6c8cb11c53f2e13a80b090ef189c311479d90ee1a943ce88c6915b237c4564fc985da08127e3cf8304193f1644c86149f8718b43784b1d901e1f5645c87d4962f1e243c28783163a2c6c32b8b1695b715ac7d64ad98c1e0f1c1e280ab022d2b563c4878715b62b543198ad89eeb1a447ba4f739ee60ff27e0c88710ad1e4e3c980029f7f3d744044fbd8376060a7ddc0030f371e743cd47a18f42204a7dcc81308023ede3d088589017081c405868f0c5a3dd23c8c79110a210027d2c083037a060c06c87e70f7f23843df480b90161e143c186190e6a0cd43c486170cea3e5e13e8c7690171e243c28783101619cc33c861d04fa1cd419a8c7785f2329a5f7c229046608b45f78c77004a0802673c47f1f49329e7b882109017081c1d983c1060e1e243c2878308ee329c39b8733066a187434586930cea09f412c829b19ce0bec7b18f7d1015339e66c8c5b1872339c0418f971f6714442004f9790a2215c3c8879d0f1e208440880031eae08340088f9718ed3dce42b88871021329e23b820707660f0418385551ee60f342c4848f0882329c66c8c5b1872020c7d9879110a20ff42018405081a32d45f7802707e53ece3c387850f1e21c400184c10022135c1fb8cb509c2339c34586bc994f1e243c2878305f6202c3c8882105a60cd439a861d0cea09f410888110f3a215c20083fd0a1e100c2028ca700620fca405c80b10a2083c5ab83fc9ee711dc3c287830c1e18142fe85930d261cd419a84930c0a17f42c98f731f66316a7dac027001d3dce2aa8fb3198e021c7b983fd10a21e4442e843f0c8a33827b9c3cf080610142068cb517de009c01a8f7307e93ece7b18fb310412d5e3c487870c6e18e45ab4fb38f2221447d8c51908013ebe2aa84771f5b143c7d5c4011f53130c7d3c85111c221c27d2c6451e81217e465885e9f470f847d0c8450f1a1e2e3c580029f3f144c25f4f9d803a07ca403c7a1100d3e6e1e6802d08ca0fda7cccf3710dd3cce0018f3303e53e5e11482009f2b0bec7c9c50f1f013e4634d86991f1f0b447bf84c09f1b221c43b4f8b812e302a44ec89d0c293e2630a84c1113b22747c3c8b910e93e1601782049f07185440588e111313e0626182d31eff21dc44388269efb23844104f7b845a083a7bcc2fb1e9b18547a682d29eef00b40074f758f0e1e0c1e083b3060a1bb27b9c4c7001d3dc6405879110420b4a7b7c02f02893db602f81649ed700bc0074f699e4e20827b3c2cf10423d963c8880b041d3d8e17d82d29ec3227430a4f55823e3d527afc81f1ebb237c3fe4f5b9eae3d667a686149eaf0b7c16847bb91be1eea7aac03109ee05127a9c6451e793ca6794885e9ea31e1c3c284f90d793d3e30a82d11e9b22747a5c8b910493d2621e8f478006217c7a2c8cb0f25017602e81189e87041c01a80f09e833cec21f4863910e218a79fc44f08793cf621e8f3b8f2a217a79ccf2d10b93cde46f88449e6b000c799c7fd11be1e2a798c035001d3cbe44c8f2d91c221423cac7951137226c30a4f2b8a421baa794c8cb11353c9e470880a9e4b1e243c182950ce9) (q (ReplayFast.packedGroup 6 0xf0410c825705da189c36086bf09f21a245c75091880e1b1a5c7c5fd0c16147c3c18ba1171e3fde666850f19c12fa6305860f082e02ec5ef840d19562e863c487850f062e5c32b8b92963f0bf448f4adf8f121e143c18b1f1fee2f12569c6050bfa0f041d9800f023a16541848447123e0bf466349df801e04742ca42198c1e182c20f87890f0e1e0c10c8ba0930f189c10142198c1e182c20f87870f0632ac5f4840f15be2e52098c00b154e261c569812f0f120f141e089df04aa086410a9052825f1e1c3c28131025e1b02593c633172d261e05d87870f06182c2fe83c1076600dc59386170c320c1448f86ed130e2e6c2939090930f261c3c487870f06424c32b8bc2a12700dc3c487870f06182c2fe83c107660c144c3891f0dda195c5cd852721252c9e01b8ad301761e243c387830c1617f41e083b3164e1a24346851f061a261c48f8b9b2122195c5e190938d9e2ed2848c7870f0a1e0c5e386cf17712c9e3c387850d7e04ec35e4ad38f121e1c3c28783164e2f145e38ad3200f18d457a4ff78cb62c2a569cad3171200dc1e283c1049d2e26004800505da189c09e805f04052b4e5938009000a0f0456982ed1fed2b4e00280bb15a602cc5c44ad38f061e245694b898f0a1e0c3c48bc50c1e0f1c1e283bb023609ec4c78b0b012e196c6054b27801200141e283c107760ecc593813f028a0bb4804800501760f141dd80590166401a593c009000a02ec1e283bb171204f47c2805f00b202cc5938627200f09ec4c38b1f8f121e0c58f4b27800a1e243c183c50776080c5934f85878a0f041dd83b320112e2627c800b154e0f141e082ed026a2e2412b89df8c16183c20b8783174a3e143c3860b0c1e105c3c18b9513be2bcc02786c69f932e943c18f858c662b7e31a8ade974b1e243c3878317432f0c577863917252e2601b83c107660c1448f860b0bfa148401a83c703a602ec5c4898697370be464c4b898f121e0c32b8bb5029e2b0a593c98704f62c7e32b865d160d2c0e3c38785025604a43604ae180c6105a553c505163d28e61e083bb2021275e83a81f0930f0f041d98037192224a618282f9123d1f3e14982228f931ebc3e741c5860a247a05dc7870f062e943c48ba1154e1e1c3c18ba50f122e8405d81c5078a0f0412b87c90c662e223e4c3bb078a071413d8783011200f43c38ba50f122e84036806f130e275c0ee82b50942041429e831d0f9102ee0e2878312521e1c5d28785174e1e245d083c507822c0c319863517122b84847825700da019c4c380bb147202d484641c58f061e1c5d2878917420714553c63515c11f1e797861483f304b400741c583f200ac3c18787174a1e145d381c50d361a645938b9b03ea04ec05c41c583f200ac04481e70f0e1e0c5d28785174e07144c387c7147202e42d7835d03ea2c9c18b81d9200d20ae46b87f48f8f07e401587830f0a2e9c3c48ba1014e2c0c32c8cdd0c4e3f220e2c7830f0a2e9c3c48ba1038a07d4581865905da33720e2c783164e1e1c3c18ba5062e1e145d383570f122e8425082b503ba07e404481e70ef217f41e383b305c220ac3d187c7107204041d480bd038a074c55341f983ce1e1c3c18ba50f122e84319863517122b84845898703f207747c281f521222c9a80bc2e1202e1f72848c7870f062e9418b8785174e0d5c3c48ba10c6a2b843198b8905c220ac3d187dd143e00f403789d70a7a056a847c60f0c16018c20e4f8583f21e0c3c48ba10f0a2e9c581865919ba2d6631382ed1f0907e63c18787174a1e245d08633171218d4570908b130e1e145d3869b0d322c9c5cd81f503f22c0c05d8b58a117183c1e383c500da046a840cc9105f6338283fc7850f060bec67587350696202a794c29b0ce9225e44b8614973f1854794843a96df04740074b5da0ea07ba5acc13b14712d463f988eb0fb922ee3d488ba968f2dbc38c8b9e817706741328659012602ec6054b098f121e1c3c28783178e2f0c584865701562e92363c40517bd1b0636386190d812d061e283c1049e095459ec0251e61247e3c487870f062d645ae891f0c662cf258fc62515f300c41fb4ad38c1e0f1c1e2811901ba037c33c491f923e00f450fc60f138f182c20e4977852a089a48fc7830f0e2d743c48b590f0a2d7c307860b078a0f0431a8ad3123e2fa420f82570cb2195c3148af9168207d41f18b1f0d8e1a6c5f5491f8f061e245ac878716ba18d4569878516be1de483f806f00c601b403389c712ee076c2508b471682195c48f8089020a1f343d688bf0d05247e3c1878916b21e145af8657123e302c04a8a1e968f1e0c3c48b590f0e2d7431a8ad300da25dc03789c700ce018c840907f123e183c302908b08ea0f8c1f28b4716a22be40498a1f943e4236837800e96a31e0c3c48b590f0e2d7431a8ad30f0a0f141dd827b16a207d43634b478f0a1e0c5af878716ba2d1c34c878916b20f141dd8c0b181e1964363900f15f1422e3c1878916b212843c38b5d0a7a076c0449089820a1f263e487a70fbe056a843c3ff210b0f7c841cf37109d420618d831d15a601bc4e3507f85660ad4569806d12ed41f61ab874ea0f7234c83cc8eb11d141de272902311a541d6402884b910e212a5a8c7850f062d7c3c38b5d168e1a643c48b590c662cf431a8ad300c62d423f2c7af0fc941ce30a884520e3) (ReplayFast.packedGroup 6 0x2f0c30286990a6a2e3c273809507a216aa135c35d0b5e09aa2d5c475017509ae0ec81a8838b2ed4367891e8263141423a41258f0a1e0c3c48bc50f0e2f0c0e28b2d0d3632fc561812513ba0c7429e80890ef20f041d98149123e0c24364870311a61e8c3f9826b149206ac098426b83b616bc5c741318f061e1c3c48bc3024a277418e853d0ef21e145e281c5165a1a6c65f8ac30292247c1e083b306121b2438188d30f4623a41ab8029026224bc1dd800f160604ac62b8baf0b4e1d2c389833f0be10716135860f174a182c0e2841c86b722f440a41c58b5600f40e2835b0c4a09ac3d4c02904ea08022d5c26b174a183c30584148557076c5c341c58f061e241358aef038a081c3c38bc3024a277418e853d03b60f041dd82ef03ce056c3f082750f522c1c40a82ab047909ae3c18789078241dc7ff8b0707760bbc0f38cbf158604944ee826b0b5541de3c18789197e2b0c3c38bc3024a277429e81db0ef20f141e083b30d2e0bb40a4891f06121b247958b1b807a095a1adc7830f1232fc561812513ba1e1c3c283c10766189451c86bd0d120c242d542a38f0e1e1427a868d0d7909ae3c287830f122f141ad8cbf158607143c38bc3024a277418e81db01121de41098b1b07020a8c13547df91ae1f7a82cc02916dd32fe09887830f1224bc014800f023a32fa82ac029001d20ee41d83a8997f17f41e383b303a117c61a68b80838b00a409887830f1204944ee892f001e1e243c185fd078e0f041d9811d038916ae0a4891e893f41641d443a584ea097a098c7830f0e1e245e1812513ba0c7429e80890f0a2f141dd8131074a0d741ad8a49160e06ac81380a70176263424f8cbe82631e0c3c38789178604944ee831d0a7a02243c28bc5026217c42d785ab149202ec05780a9160e26341568cbf8ba6012c0248b93185b423c57745d383b64222098c131038700d401c81c2838b07445618149038912765d7813b1659070e307860b078a0f0412a841d174904c63c187870f122f0c09289dd0a7a076c04487790c1e182c30285fd078e0ecc0e98ac30262174c0a58bb5092614842938bab0d22414c0e184c509ee2ef423580bb0846127465f8c2d20aa2b7c0638a49014e26320e1c009000a04943c287830f122f143c38bc3175e04fc34c81ab0385414e307860503463d44312846a8ba71e0c3c485fd07660f1c0e98ac3024a27742e9814b1769174e3c187890bfa1e1c5e1812513ba0c7429e87790c16148429384b90d92174c34b84f90e0641dc5d745d38bfa182c3c18789024a27741d983c703a62b0c29386c90a421a44004878717860c7429e81db01121e145e2892f0ef2052448f85d30dd2134c829821b007600f40ad8f2b0fba1a6c59687a302761fcc5c78a488ba71e0c3c485fd07660f1c0e98ac30f0a2f143c38bc30c161484262858b175e1a640e1cc57037a30d2098c7830f1217f41d983c703a62b0c3c28bc50f0e2f0c307860b0b96174c2e88bbd17562ed42908493098a162c2208baf02621a6462b81c31869426e497800ea1331e143c18789178a1e1c5e186990d362ebc09a8b2c824b0f141e083bb0766402401080890f121e0c4978787178604940078bcf80be01847e44125878e1e143c18789178a1e1c5e187790c0a17f41d9811d023e049c092812303a22ebc59686c114922b0c2d3869906ae2f3c5c78c570fee05b43d68bbd11de425e2ca87130e9540a681481a6a123022423a4cd58f121e0c30585fd19aa41f6290851117693cae18e870302b6236c666c8930fc532ae01c800e971f0d740d4449d8f121e0c24e849517552c5e08f84d096131a6c83e46c7881a1b1a494cc9507820ecc4944ad38f5a076c3f1815a9257183c1e383c501be045a415c5f50fbe235c44647cb8f521f2a10cc60b0bfa0f1c1e083b31fe200d40e941f987820eec17741a381761e1c3c1860b0bfa04c45538219004607e44958ad30c2e18640d1800f023e3cac5c741a383f224ac3c287870d820bb45538219004600f409880bb0f0617f41e383c507760ecc56f8265001e09ec08e8b03024a022405981d1161232ac0eb8ccd0cae2c5c4f08a4b176214dc18e815b0b5a1f7c41581a2999b1e243c28783178a2ebc52489dd0b5614d41ae831d170f056c5a881a8962f075c05d8adf0f0a1e0c32b89e114962ec429b831d02b605ac3ed8b870f6241ac12c8819162e0aa41c0828099571e243c28783158e195c5614bad8db22c7e41088c991c22322569c1f90f0a1e1c35e868915a62c7a5c7ccab0f06183c30585fd0a3e3fdc5d6841507a62e3a569c78503f21e1c35e868d0d161a244958aa701760f041d98ad292571e1c3c2861b0c421af20fcc0bb0f121e143c1860b0bfa135c27c81f90c36187c49789310cae3334848851f19c2143c4955095867e3d32849c243130d42463c387850f061a2437586ed0d7e142417882d5196b12fc7bf82ce97d31e5c0014b1f87820ecc1848b1f19c12e86011800e83f32a9c307860b082a13e40988aa7043202ec0fc8ba10c32185c3c387830c1617f41e083b30a421bac5c78309123e10145f44ba1954e02ec3c3878507820ecc35f86890d162e3c5d08ad38612247c569844f17d30bf465a4ad3954e0864011813115a52e862028caa83f3008c0fc4aa787962a9a10cc0bb17d24244305860f082e2e843c38785078a))) (q (ReplayFast.packedGroup 6 0x1e2430783c5078e049408d898d0266182c1e081a317d602ec57780491fe22772099c7830f1203f45248785178a1e1c5e186990d36127205dc7830f12183c1e283c7024a046c4c681330f0a2f143c38bc303862cb434d812507761e0c3c481a3181e02ec49783c519ba09ec22d802f03ee32bc1fb84f719a904ce05d81250f121e0c5838adf1f1503f609287850f061e245e287871786183c1e383c507820eec1d98133023640244c689dd01fa02ec04a8bd300922bbc0d18c0f0d362cb40e18adf1815070e1e283bb201d03f6307812501fa181423841338f0a1e0c3c48bc506ba16bc3c38bc3007a04cc5d781c305c2277429e831a85c3070c07e87850f061e245e2835d0b5e0764092878717861de43078605078a0eec84c8135165a06943fa87f70f4e1eb441688ef05c21d3c0f3827b10f5070e07e81250f121e0c30786050bfa0f1c1d9816703a22b0c0b5816d17022ef42cb85930e6211644ee909920a613dc6078caf198611b422880ba826703f43c287830f122f141ae85af0f0e2f0c3bc86050bfa0f1c1d986990a6a070c0b381d1158605b45de85970b261c4c25c874b11da1e9c09941c38f061e1c3c48bc30a6a1e145e2869901fa0d742d781d9024a1de43078605034a1fd43fb87a70f5a21f447784e70e9e0f4423680bb0346116c60740fd81fa04740e143e98a6a0c6e0ec831d02b62d440d241c38f061e1c3c48bc303860fa40ce892f0046003c5e7813e83870fa407e87890f060c6c5de858b024a183c3058605023a070c3c48783125e182c2fe83c70766009c007803503a614845618bb50296277484c850519a90fa607e811d0f121e0c07e81670a720fa45d745398f061e1c3c48bc3078a0ecc1dd83c12012277418e853d0c1e0f1c092811b131a1e145e2835d0b5e076430586990b5606943d187f50fba1e9c0ad887d0096139c5c983d1083d0fa63c18789078a0ecc1dd83c12012277430783c7024a046c4c680fd06362ef42c5892f07d2003c29c85f1009230b22f8c7830f12183c1e283c7024a046c4c6860b17a6025482b80ba8a731e0c3c483c507660eec1e0900913ba183c1e381250236263430585fd1726012c83e8be487d3135c3c18789078a0ecc1dd83c12012277430783c7024a046c4c680fd06362ef42c5801107d22e4c0258bd317ca0254260886f00621e345ef884507c10fa6307860b07d2107a18dc555063514be018800e863703f40ce81250f121e0c49785fd078e0f141dd83b31fc204740ca81d301d603a4836825e82d30f041d983050c620c2207ec4210f121e0c07e8bbd0f061e241d985fd078e074456185cb02da1e145e2835d0b5e07641dd81a50fe21ec4440856f0e261c642f840fd8f0a1e0c3c48bc506ba16bc0ec81250c1e181407e816913ba42640d28c570fee068c3d688ef170e11d20b4c0fd0f061e241d985fd078e07445618785178a1e1c5e1860b0c0a052c0a48bb5123e05a418d8baf098a165429186e50e690c6e18e853d06ba16bc0ec877907820ecc34c81a50fe60c6c18441698f061e241d985fd078e0744561814902961e1c5e1853d01fa15543c28bc506ba16bc0ec833508b22ebc34c81a50fea1e9c7c0813390fa139207ec7830f1224bc09980fd02d2003a22cc7830f120ecc2fe83c703a22b0c3c28bc5125e1e1c5e187790c16181429e831d029605245da891f098a148c2ca86c90dd21b94389862308b21a5c34d8507165a18a451c445986ba16bc3a5907b0e0504ce3c18789076617f41e381d1158605ac5c081c10f0a2f141ae85af0f0e2f0c3bc860b07760d34389858902662ebc0968127165a277434d83170a7a052c3a58bb511d2148c18dc7a30d92234c38141338f0a1e0c3c48bc506ba16bc0ec81250f0e2f0c3bc860f078e0f1434c85350e9623a447688ef0f461e9c3d687dd111621f43fb85f509ce2e3c22c80bb08822eac24c8497131a2e4c08d908b00d600f457789dd0636056a07ec7830f120ecc2fe83c703a22b0c0e081bf02662ebc3c187870f122f0c29a8785178a0d742d781d9024a1de430783c7078a0f041dd83b30046046c80485ab131a27743d1831d0fba20e4445815b075203f42fa41338f061e241d985fd078e074456181250c1e182c3028133006227740a58bb5098a070e2838475034505a63c18789076617f41e381d1158606f4092892f078a0f041dd8169038602ec222892b131a02545fa8035007240245e9824d102a27720e1c7890f0611042978baa82d306f40ce860b0782070c0b48ff121322e2461a41698f121e0c0b4860f078a0f1c0928117131a06f45fa808f00061e5c3cc8825001200140b5819d13ba04f40a482d5059914be3c18789076617f41e381d1158605a40e081bd078a0f0458488e90f46222c29780350072093450f8ba48a5f1e143c18789178a16bc0ec81250f0e2f0c3bc860f078e0f1408b8bf51836263400c8499000617d43cf852f0a723eda584c7830f1204943c28bc50f0e2f0c3078605078a0eec584827b08ea2c1c5c381f9165a1a6c63a8269181d2e1e1ae85af0ef218142fe86970c4a0a8c84b4b098f0a1e0c3c48bc506ba16bc3c38bc30ef20f041dd8b090e9e40545964b038c520fd243dc47115be02ea170c69b062e0b8240ac04915dd16ae3c187890c1e0f141e381250236263443d87f30f0a2f142d781d90f0e) (q (ReplayFast.packedGroup 6 0x187c30e83bb0766135441c8589069928be09085271071287e4108f6293c310044efc6d710aa233645c88cc91cb22e447249c7878e17f41d981d282d3163c40541318c5e05a409847c18f121e1c3e047cd8f121e1c3e648698f0e21a456a498d93be3262098c98d07660f04183860b0bfa147c0c880bd078e1ec40e98383123e064405e87890f0a2c345a58b4f14f219bc5a180c712e6271c130906316622b6438b8131167d271e5868785169e1e245a5833504b22bdc32c8ca7192126361c18191017a17f41e383b303a61ec413e825f07820c1c305851f0f121e1c30783c5138e2d2c5a6811704ea093c4c649df8a1e32324eecfad1919271e4b980c514f1263631a8acc92fb2a7458a80c512f90646317819092ff238442883fc8ffb185483887fc92d70cd44bf47a38242164205dc7890f0a02ec5dd871716ed064630e87850f06064439a834b10163084316896b0f4525fe3d882d292d71e0c30e87850e6a0d2c405873319320ecc1e083070c3a185c3c487870f0a1e0c30285fd053619e424785930996131c3d886bd0a32325437c8b4c92d31554261493180660802497c6430c290296052827a92573ee410849299ee60842476cf27108d238e32380870ada10fa3cac79511c50646316819091d315ac3fd48a188ee3f820b4c7870f06182c2fe816890fb08443cdc0030f362042434c63516c91fce30a80030f36227a154cceb1932316c19f8ca683230ecc1e083070fe61e2430585fd07760a6c131834d02ce1e8c0c8818b0242149c3d8891f05520e0e28c886885532c345a58a7916920e0c15481d70b96071c14187f9112620723d1c3b307820c1c30f8b410f461ec43fb47f38c5a30841e083b3060e1fca43dc27d194d05a60b485210ddd1ec617e8b9a8f4f1ec43c487870f4e1c5c56a8b7f0c722d8a3d3c7890f0e1e143d348698a2233623d8c7870f0602ec7e487b10c6e2e52422c7251f9e130a41cc61f0c3a20b62c584d4904b100440ac00310a223843c747fb913a130a3fbc7890f0e1fdc5ab8b390c6a2cea3fbc7890f0e2b3c568863315951fce61c87890f0e182c2fe852705fe14645a68b4b0c6a18cc15947e39f06083a3e6cb4b159a18d45a647c195ca2b9c3198adc8f631e1c3c18fc915e51ebe45086148f5b142420047a797822bb431c8b908f47187c307860b082a10743ccc0351f69019e38e871900cd1e5e30f8617005a0fca3c6c96912fe03444a947798c863f1a3a7c6e912b203444b546e9818e032453346e59e5e0ff203dc1bd01b2000c7a287c080f301ec00280788d8f076418c815a8d4f1a9c35b86228be30b0408b45ad82ba050a20dc4b70592046220cc4190c12106a2d5c3710eb114e6252903689c712b42d98612893b12d408b414786ba1d320a0c147000e0502236c5f70bf611c222cc5410bbe129c30943f583b20d440b981a48353077404a85ad03510b8634683cf023e13e426942b39026083a151c47107e107e61498262826f1194059406780ce02ec3c287830f0e2c9c5e340678c1e271c3c287830f0e2f1c05d803d0c6618d45cb8af5056601bc03689e1131e0c7429e84a10ba61e0c3c280bb0f0e2f1c3198b970c6a2bd4036898f00de019c307860b082a0acc01e82e1026e022405d84a10f0a1e0c3c38bc713c214f418e81db12621de40ad87e3112622fc341908d14960a8c04a8b0b174e07d41f18458826f022405d87830f0a1e1c5e38633172e18d457a806d131e01bc033860f0c161054170813707ea07e422cc14320de051a1fac7850f0624c41f18ba7012a414452542b381761e143c182b3056a2bd4036898e85c31e143c18787178e02ec593860f0c16107405d87830f0a1e1c5e38063200d086644987cc80bb0f1c30783c500b9040615a84a1020104de3c287830f0e2f1c05d860f0c160b843c28783026e1e1c5e380bb0c1e182c10c41c58a2212fa09bc3f5004604dc3c28783126202ec3c387790c1618142fe83d1038a14145d886bd0d161a244ef851f177e2ee425d8ff7179a19fc27143f58f0a1e0c498860f0c1610745cb86c70a0a00c41fa41378f0a1e0c3c38bc70176183c305813705c3189410cc415164d04de3c182190f0e182c2fe8f51026e148437781690dd508663468689026f1e143c1860b0bfa0f041d9851f05c20c245638b5f043204da18dc03d0ba50c3647a886909050b863c287830c1617f41e083b30a460c245dc814f123d0a8e05d87850f0619640498a4a838b189415141c3823a3daa0d1c8930fed04ee3448622826f2ee40a689e08267189431140fd81fa291c5178179140103f607e8a9502da2df2098c65719c904be1f18474824b1ebc3fd40fd82e605ac55e40bb824a1e0c3c480fd149202ec011906f125e003c3c187870f122f0c07e8a49026604c409789dd03b602ec01e87790a7a3cac364860b0bfa0f041d98037061a149c0e24131817604cc0988037125104c609287830f1203f452480bb004641bc84d40bb8266049405d81a3181d02ee05d81250c0a1e143c3860f026e04c436041378f121e0c092860501fa292409d8137017624bc307860b08ea189420e83f4826f1e1c3c2813702721b020d1c7830f12183c1e283c7024a046c4c681330c162fac07c8c351f0a27740258b93034600c420b41a38f061e24092813301fa2924837892f001e00e449440bb8f06) (ReplayFast.packedGroup 6 0x127209bc02d026d24be0198b028203077408043f58b460fd248fc025212522661e58af890d30f3c58b4857879640fa428c02b1f9521063c28ffa8f0f0c9c7ff4783805e3fe208dc1e5023504560f281148233079408c43f387960fca08bc1e5022d06e60f081b8888b0f3422241d383be074a0e8c1df03a10fc61e583f087ef0f2c1fb44d1879e1342267c3cf099d13361e784cc87df0f2c1f744d3879e134a26ac3cf09a9110e1e68442888f0f34223475b8f0a1d6a388c7870e211c3e3c3870e8e1b1e1c386470b8f0e1c2a0e7c1df039d1dde3c187768eb31e143ac47578f0a1d5a3aac7850ea9106e0f2841a90730db481348378cfa11dc33b482d875217d48158840903306ac0cc480d906e0ea2405c3a9108621023fbc11d03351f1608380ec878b143c1e2407b810601ea3d8c0870f13113c7a946f3810a339a368c27d04c51b2e34686228c1f23d440c460b806a2e82302c46504f517f679687fe89930cd4224c26504c10f1e149803901e90f162b38faa87830f34224818f01e90ece1498039044d0e0e1e6862281770d2c1314067845a1b3202ec05d1e4a019c05d805d1ee905a6796882081770174792806700ba1e1c3c1860b0bfa0f041d983050789019e02e87830f1219d414d8f2502d2326405d860f0ce617f424984770f0a019c2c58fb1070632743498732870721444708899125e3242033cc990f0a1e0c30585fd0a3e32344c6840110a223844108871098612fc2aa838305a20cd4033873719390e0e26b87870f0a0b543608c950df21a7c5db41698c1e1e0c02e87890ce617f433a829b092602ec1e681690c320f1c2848383024220b21e3c05d0f061e2433a827d0ce611dc4958401101641fa1ddc80d042105a60b4860f0f0601743c486730bfa19d414d849301760e0c2c5812104b20f1c1d981d3033505a6307878300ba1e2433985fd0cea0a6c24980bb02d20e0c2c58f2507660f04183827d08ee0eec67582fb12522d5c41c43bb8f1201743c1867504fa3c941dd87f707660f0418387870f0a0bec48f86cb16a61c545ad41698f0a1e0c1a581690e6d0e0e02e8f250f061e2433984770cea09f41c143bb80ba1e0c3c4867504fa19cc23b892b101610021c1c7b1070624aa154c7c507f906460de80d88177183c3c1805d0f1219cc2fe86750536124c79287870f0a0aa47ba84c9191a02ec34786ed0dd61ccc39a82f10a12155419a8f80817701747ba8c8d188e0f343c387850c1e182c30285fd07760ecc1a68c9d0b2a0cfc2b5844701762de45bd86331f222d8464a841503220f8c34486bc899301743c18f2505521e1c1e083b30992142418286ee8d9b0b7c0f644c98f0601743c4867308ee19d413e82a90bfa3c947ba87870c1624ac17883c58a421bca154c60f0f0601743c486730bfa19d414d849308ee3c943c387850c160f041d98307055232641e284c90d261a2c28f8c8d131a32547d686f90aaa2ecc5a68bb70e6e096458286592101132662387870f0a1e0c1dd83b3069a327419f8adb191a1a3464a86f9170a2cd45c186d10e2a2dd42648b78878b0f3402e87850f06188c1e287330aaa16244ee43c5988e1e1c3c1860f0c160eec1d9834d193a0f1419f841518fa10145978b670d9a2d92154c05d1e4a1e0c3c4867308ee19d413e829b0551202e02e8f2510a2238444c86150c864202154c7b110ae1ec440585190551215e4958c21188e100404187c5837a3faa3e1c8350f891b9644387c2878b1e243c38785078a0f043128629192a093c64886f90e7e190c5e08af10c2a18dc3724839841a20443e6c88710ae3ec20c8c60f0c1604c61f2841480bb18bc02e81310322187c3c3860b0bfa0f141e083b30c5a093c12a8307004a1f344348839138a0484525800f0f62149c02d891f12ea271c3658ac2938f29e40638972938b18b43e6886910720f1402e83c1049e095401281310c3e18741e3860b0bfa0eec54e800f0a4e3db426a89c5088a28e413081f5204e04f24e2c131032218142fe89c520be165a4e2c47f190921a60c880bd138d20e61e2805d0782093c12a802507660c1c30f83c70c1617f454e800f0f62149c7b68a77138a052c5a147cd8c5a04c40c880bd0c1e182c2fe83bb0766124c3378a4704c628bc1a647c18046093202ec62f00b91e9e01b8fb480bb04c40c8861f07760ecc41c866f0f9a01743e0847f190a291c5258c9d069a311c43487a680bb18b43e6805d19311f360c888390c5a19bc13e81310c3e417c3e68ceb159a1f0453f847f04b2331c3d38a4b18b621a619f8ad50c6e21a2566c13120be064430f84030f620aa44948a4b158711fc6634a7f8262417c67586170fef2fbc3bc8ce08f9b0ecc31683c1060e017417d87f680bb064405e83b3107218b41e083070cde187c3c383c70c1e182c2fe8415083a009c54e800f0a4e1ec40e9805d0f9a247c3658b4512eb29fc0638974953b047c0984a498df21b5a3e0c7890f82292431c8635171529263c48787175218dc5c64839907229243168c989493098c098906b0242064405e87890f06183c30585fd0c5a19e452484929497162c224496b84ea11d241cc2630262064405e87890f06183c2fe83bb076619e423b8493148e0d344b581210f5a20e24b5c6c904c62144470882112d529262938a38948f04c430e87850f0616243994a398262)))) (q (q (ReplayFast.packedGroup 6 0xcd42aa8722a17309f412f50b785aa42d601481ab023a0512859c1bd0106060c3f38156a163144c3fd50af806a331a856c509175142ae01b800ea153162c22350a7951629c40a689a2a14b09ec13050a388ca1112850c4f909a1427e23a8446a13b19145cf497f88fe25fc834509b8a120fea84cc6930c45277617e89dca12f00dc012824300ed42260129088a127142426148ad915a198a847c2fb1255423600e83e0a11708b41065089848608025aec01d16b942067cc84bea0ff1e84454507d90523d5a5d0c037174132361148c8ca0f7007482e507788960f7283acb2f080125a64b48fe0a0e31be4369506fa0ea07ca836c229206d41ae7e083fca0c7020c7dd505f823a182a82ed07307bd415e83c883ca0a7159c26150518882164281fc2f91e9940de00e81ee8f7b01f43de4f659eca1ffa815c88d0c81409e21d897f92fe217280fc7b910b140561218ffea01f1f7c0ad500995a60ea2803c01d080a2d727ffc03704453fee00d8ff9880a0f747fbd08307f93f560dc836902853f3e2de8fcb86c606e27e4c5b10b2d3ede01983f29853309461486129f6b1a4c2c6812109a53e4640a83fc9f171be431e4f859f1a130a56ac27d15a93df628784009eeb05a41674f6d889e0f8421e8f5189ae15542694f4585e20892797c11f0d263f42795c2ff041d3c962848ceb89ae1342673c50919cb135c2664ce18b1a04845d94cdd8952410266cc4770cf5335617e82d2998f0f3c82e4cc386ce0adc1e44cbf8e761cd42da8be4980f301c60283c898a3314462783c8995f1be43204c9d85f60b3a64cc6f90d4532562579040992311542278da4991b0b541014c8585f62e9e1078229174d31f6466880e974f2e9c1014c758a1e0ffa62dc5b908e1315e80f8764858f00cc3148687058e0b0c1004c4785ca261a61cc4d7186b15542604c2d896217c2610c11d1c9d306e00b8d28981f00840074c0b84ae087a5fac44f07c12fbe7a58be897d71cec39983650eb52f961b5875a97bf1a4c26984d107e215fc5e14bd38d2621a25aecb5d07b9230e23f88c295e3112c1f8430f89a61334003850915e10c2e18783ad0615230e46183fc979f09f41084bcd8466083a5e3c11f09e6134a5e2c62509ea0fda5dbcbb709a52f0e2a08526978315cc2bf8612977f047c26948ad915a225a5decf5d15b12eee27a8bb989a22ede00383f6976b047c26a4bb38d2613525d8c10901612ebe7d083dc975711fc5d4cfc108012e9e16a82ce974b135c44c4b9b887e2e5e7f684c0972b3d2c1694ad18ad22b425c9c2fd16bd2e4626b84c095b308ac56c4b8f89ae3e1c25f4b8d802a3eea5c5c2ff04212e1e80d8156970b155421f4b83919a221a5c0cf39087d2b7e23b8ade91af235c4674b7f8ff220c25becf8d097e3eec1eb83fe96eb1f1c1ff4b678896135c1fb4b65889e2e7a5b1d07315e52d8600e80151a712d7e16f82ce96b72b0c39a4b578806135c8174b538dae18e41074b5185aa08125a5c40507fd2d2636b86d30ef60dfc4c68764968b10341ff4b43848607fa5a0c8d70c292cee23f843b16733ce42004b3587e60fdc20184d716630ffc597cfa7097d2cb6176878302861b0c2a8870e95df0f2c577892e964f05543ea8be8962f005c7dd4b159f76209c1674b0d86420c223a9c68b0e761ce43b7875307912c2e1728241130d2c2631488c4960f12c408c4b058aa2050a581c2e904090a36317828d047e088a57cc88b103d2bde16a81fe95eb0e440e94af3889e005c1ee4af1a05e2bbe20183fe95db0b3c26b8ae785aa1b0a572c40707fd2b762548adc95bf1d7433d4add858e410256dc23715b300540f74ad585e2089a568c43f1fda228a567c85f087d2b362aa873895870dbc3ad4a9d84fa29fe33e86768f7b03e400987930f7a028253bc2df148f0b3c51ccf5f03e528be1e581338d1604ca4eecfc511921b5a4e2c4e1097d263644888f892eb0cd444348f585fa2922475c1ab0171238633e867291bf18a401983f691af3e3425f48cb913a228a462c0330409230e21d840308960fca45ec78f11733cb41ff48b19fda10f2455c4bf1f320f8243bc68b10ed206608e8818914b115421d46378c6e1982451c5690985227e23f840091271a0c45d886c910f1b64261875d0aaa1cea151c3cb0545210e3bf8f2a83b307647ea43e98b520fa2363c5370d8d16b601185ac828f1df40a3483586423df20d3c1d9034d06960ec81a48ec71dec3b147658ef61d923afc77b0ebd1d863bd876081ff077407f47038efe1c0a3a4c77d0e9104160ee810482b7076c0ad474b8efa1d2a3a6c77d0e991a0e3c086829067210c419479f91261e7a3fcc8930ff1000e41a8002905320d441447ef906a1fba3ecc8350fb11ee641a87b88fdb221c3f647d7910e1f5a3dbc8870f6d219e45e8866803f235c00f488391d6220a324c8f50c91220647a8880912b22e446247eb91721faa251c8cb0945223e46588b08f7b232c3de488d91c222923dac8e10f69222e46f88c29113237c45146499156192230ac89f0c2917d644a85f490db223c2fa483f911a17d241ec88b0be91eae44485f4894721b425143a9907e0ea23d2c83d0751007e3d2801e8f3f1eac00f40038f3e000a3c7c78f00051e161e58f76838f075c0e3410383ba040a29cc5d90a7116ae3c285aa8be307942f8449d83ca) (q (ReplayFast.packedGroup 6 0x7940ef8477018e03bc5f94b278022265c5934b1b83c626dc4e083bf07620c22565c00703be078419a816b03262fda4dbc20b000a18342ff81e503be078c17889b7045201e41128bd10c6230442938519127601244e749b7805e26dc0118bd0932f02fc4cb8bf2936f0f0c1df8b1b0f81265e002914692c3135c0a047c183be078c5278149136d082e0188bff00220efc0f281df07720f0c1d881e317fa1f0403c8bd1005e2fec1158961149e26dc4cb8acb0292082a565c1e103c62044404884b142f3d74505c3df03e2280e26b82d50281265e00281e503be265a4b7c1e503c62b2c4e0804912dd265e13e80c501da2fca3e0c3bf078600bc3e04943807a0efc0f281e10786078c4a189970092280c5058a17042600bc1264a1783c607844cb81df13de052450b4a0b83c2077c4f781e5128600140768a0b018a2fca8ffc327063e0892581c273160547f62b584c2a3f701c403b84b50be124ee4ab8149127547e623f8824a3ef01dc0388541096a184a294c6210c361af4361836b064e0f22292c5290bf214928fac3cb0bf617e420a51f3863a1c0a5becfc116f947c61eb84bea3df17a40e9479788ca1e5a8f6c631200947ae2478444a3d30ba41e4429f8f660152146c62f006e00941219089202a0a34101829f08e6017224ec1ab032511ce01b8025093a0ca419184730405425e13a8260893b01c424e9096a3cf1e0c1e451e589ae050a8f1c5b50eb1478601591df85c607fa56ec62f15b947763ac86c4a3b70984131827304de0a441e451ab84ea46aa334c4a90cd1476619283c8a3af189c09d46698cd2452c82051aba356097a8e2c5bf2389475620283dca3a713848a251d18bb61cbc3bb51cf872e0e3413151cd8a9a1524497500d871e40328e5c67123931cdc8e3c73b0d161d6a8d6c0330c5246b28e2d115231e1d628e1d19f0889470633991bf8cf60af615e9040a37b175c30985410a7e24ba8ddc4590bbe24bc29f8612a33f00cc314919ea2df175c8b751b988a20f728d5c29904c200ac13a87a9234246ac1024b9b8ace2e6a8dbc34b236b19c439b5057a0ae1d2a8d9c005235b098412f8201040a46a41af91ac8aa315447f851ab86be46aa8d8c4030896409a8d7c34b033146b61c491ab85720f228d4c205064e08028d3c025049608028d2c2e3234700941258202a34309d401587a9064e08128cfcfb7091e40e4223519d80122ecc269853f0a4d466e07c8054a32700941219192a33300e431782a1044d1ee63dc8054a32f16e4309519585d244428c9c20106ce080a8c8c27304c1463e1b28260a31b09cc12f44738c2e0892237c4730c0611ba5a1c0251685462e1b18260a3131bb437a85430e211ee63dc884ca30f101c1ee5185865e095a8c1c5451fe1460637c917fa26a19028b6c56722d9458e14980390c5e458c0fc517d8b122eca8bdc26306c2097a8bcc2870586097a8bbc29504bd45d61a181ad032545ce8968154a2e318bc33d516f8a82138a8b6c43f22d73fb42615169852a088a8b3c295017545961a28260a2c7088c8b0c25f070e0c848a75151a2a2098a8afc5e303a545762f381d2a2b717740e95159852a18bc8aa913322af0e2c0e951558bce17a433d515384ee09828a8c25f229f0afc1b083c8a29b18bc111481b8fbe206a10fd00d043d452e137825ea28700e48a1514983ca078c01b8025048601c28a3c1e503be450a8a2cf9907c1450e14980eca283181c3088474a27f00a40584f999f32130289ec5111f552ef6115820d177a202289dc22b133e1ffc56c499f83be078c7968f270802083c0a6814f133d44e6018813e93b307940ef81e313b224ec06389aaa26f101431f83fd226b3f044535133852a098a898c0130f1d44be0ab8401225b1f6442c512b8a7e44a62ef8612a24f18b43b486ea95bb19d433d8add044544961c585dd031e0742052c2c10149448e7938f2d07fe1b3c10751218576097a88fc5430e1d44761978710a2370c5c34d8702a2331784373c3930dce1dda88bc26304be0d84160827aa22b0dbc3ac51138592046a83fc2330c8241fc1075111836a1fe6014813c81f71fe444880fb038d443e2a887108d531aa4311510d82be104c039510b8b12111a884c68f1fcd441e12f838904c144162d985b909a5440e05c80b305820462880c601036e43fe2798cc3828a04fc1948ff080bb0174661475380ba1d4a5e0c05d1781138e02e84e288b3017422c503980ba40e2822c05d2089412e02e904a8c27017430943c980ba0f2287ec50f07f543ee0de82fd14f143e62aa88a0a1ef112c87ac477088943ce19a8262a1e315547f050efa1922aea589c16d14592c4603e8fba961f2c445898715161d43b641482d093af00744eb83dea1d711dc1fe50e9806e090c11250e78452080a872c26504bd438e27088aaa1c341cc1f0499b93ee05244cd499393d6052c4c950dfa03a1d92519ca33154a05ac5b450dd824216340ca4a5b93ca296c0b98a5496570b7c59550db820e01ca86cc34b04c1435e0d181a4a1ab08a432050d384660832868c021198d433e28c8ae385fe0aca528ca5115c6031c4b150cd85f20b3a865c84b07bd2e5619a8b94a1932dec0b58a448323020c0c840d78f7e035a863c11f1fa143162b484c09e773cec21b50c3803a0f72860c4e107bd42fe7b090bd9e960b3a85dc261088e) (ReplayFast.packedGroup 6 0x189c23a87791852294460c8c79016209945ae8229045a08dc60f8bd5006e01c23bcc611078641040419217227e32a49118778a27f020c22286070c2211d422581e103c6000489f83dd07c2100c20784d724422f5c08e8029027d44fe04188491f0e2134403885d0aaa130426b81e503c2078c0008029028202c409f82d504ca04740f98c3e8a3f1114225885d03be07840f180010aaa147c912807d01062ffc5fb8405227e0f72912c445089618342ff86110c0e00045f98c2900fe30548ea81df03c2078c89fc84d109220a47c384c109ae04740a0819305aa194e19a82d08a3f1114225860d0bfe07940f086110c0e078c428851f185230643298a5118f22d74114823717aa44ec0384c798c0e18442ff860d1852100c207922117a9294630386110bfe183461480890042107c5ea840f0415194e0f281e104ca44fa28fd21703ca0784428861107864104222844b0002147c6398ca90ca60f744238f272116488c64746539952100c207922117cd147e90b808303ca0784428861107864104222844b24461de452886430a3e326c2c78c448a3f0efc1e186112082488c127808310ba147c3294a518002259644b8f3723a9147e1e684b90c1a17fc0f281df0b1e442462c8c3f0a3e08b42878a508ca7190c90b81e50772181c000875918f2422c116880912ca3d7432981ee8ef331946248c7b0b1e08b43bc8cb6a44718bc14a8676a44307940f18021227601ca05fc1e503be078c05f814f1275487e30686070a0e48761df81e10772078c1778140a3a700048e9521583ca077c0f081e32429486e19a9032a433144417c8f80a42f07940ef80cb019e03044aa52159336022c49d4ae9823a313a42ecae910ba4854903807d241e482a90acae910ba020c03f920f17e5484e30681e50c22078c0388079004e1052907c1e503be0a6c24780f2a41730bc2c58c14a27718340f2861103c6105449b807895d3217489d858903c20794574802101620994905885103c6483c0418c1918760cfc84282d5023e04f2907c85d077244ec2c4858b07620d34131827d03c2079457480210162099442881e3000230fc90781ef03e608a416a8071001204f2907d20f10ba44ec2c581e503c22ba401080b30896078c00087ff100a3c9c42583dd080601cc03c8037045248461068c44a27707840f28ae9004202c413280b30896483c905885103be078c0008c2f18e2020c627913b210a07cc19a88050326212c00483dd240b100c039513b83c2078c89d4ae9a40a483a4b2cae901862592907d20b10ba07940f081370c1a17fc308860718523294041858b18914816306885d03ca078409b8611082e2144044920518e2483c5f15205a416183442e81e503c204dc308841710a20224902808318322f54907c407241d48162c5860d03ca078409b8611082e022461f920517ae483e10580b30162112c132920d846e2d72905c85d0536250a5decbdd18ca2ef463d4fbf9f7e07ba904c40704562d72900c1e503be07840038009240202ca903c3bf07720f0c1d88c070b162fda902d2030b16101c5f15203880e2f5a900c44101dd44ee16a902ca10b00046534f3b83ca07845f84ca794720b425f8c0290165217642e85ff03be07843088493194e32ec6158083189a43740908cc903260cd479d8c8117e240fa79dc6110786297a653c1df03c218441e18087010a305461790dd024230ec0c98647066a40fc60f8a5f8c5e0a54527d0410ced21760f281df03c2155442e829b04c603b419a8005007202cc5278081010e2ff45fb80bb1826191c81f4a4f83ca077c07680350072001413183351976293c05d8cc914be2fc63218cbc90bb07940ef885d164f0a6c0764a1785f2084242ec44b0aaa001401c8035142e21744cfc29b04c521761df81e503be07841e18a4f0102021c5fb8c4517ae02c44288259049a30fc62980f30456191423b899f10ba10da527c1e503be0784626807f180602c4428826504b203cc23b8a4e9637002c565c62d0d22188a52fc3b1077e00e418281e503be320466482f9194e0b4c13e8821104603cc7968fcd08ee10047d887250a1233143ae862d0d221bd250bca170c22181c2384a4f877e0f0c1268c8117c231ac52789b6942f00e400481e103be064c002803503ca02c4132833508961554428834b04b203cc23b8a17190232f466482f90c863d3250bc3bf0786093452f8a171935297e50b8c7922762fc2527c22b133e1ffa50bc6471e75282e39f88ac936f32045f08ad918d5250e0f281df03c203b40798005088202ca49bc3bf0786095c01b824e841700a410547b986ba1d2a166c60d0bfe18c4293420b83ca077c1668951041626dc53989371636293c1098a5f000a03b45f980c100622ffc00883bf07720f0c1d8802f17f607840f180030f16213450b42cd926e00c45ff802317a2250c1058acb059a2c6c3dc499797de0b4a3dcc3b107860efc1dc802f17f6008c5e8801103c2078c4cb8b8d000620144268a0a859b008c5e889b7005e00443dc83b107860efc1dc8bfb059a20843da823700a91ee60118bd100622ffc017801103c2078c16a814109ae2c9c3dc83de964f0ec41e183bf077208dc5fd4b1b83ca078c114804900f22f4249bc03117fe001c00881e503be078c49b89a5041626dc58d8b270a121444602869109a2135c84283fd000a))) (q (q (ReplayFast.packedGroup 6 0x78430883a9034606a4519860f20062aba307c1e103c6258219ec51109850a0e0f083b90c0e078c19e8a450eb60a0c35786ad0281169e02482b120110a0e30383b903c20cf452287590eb6077c4fc8377135a18441e18a43208229042d383370505085e1df83c303ea093c10b8262850707840f28949056a0c743bf81df13f20754406860f0c6a281414180c5018e28343388a3a8507077c0f089f9120a05241418a1d141a1d0e1df83c30cda084c43b824e8b4f078419e8a450c0e0ee48e387588acb1a2c39d433d83be07844fc8377135a0d4c19e8a43063a14f42b2877d03c207944a481d50c220f0c8208a41056a202c478873d0672169c3a486f919be1a3c39c45a783c20f0c3089041148218cc51881e51292128429e877d03be27e40ea86571466169c0e085f48b4f18340f086110b4e28f41f184148acb1df40f081e51292077c4fc83390bfe075430883c3076215943bb80fd0baa410452082b518ad1596364833919c61df40f081e51292075430883c32082290415a86350cb2202c5028a0711ba1c0c88d86970f0e284219ec3530efa077c0f089f906ee07944a489ad067218341df81d50c220f0c19e80fd20821c3c3888a410d921a5c15a876111ee23ec83c880b0e960c542d38a110d6a28f219ec73d0c1a17fc1df83b1067a1ddc386868b0e710cf60ef81e113f226b436e814914390ce62ff81e107621c4c4c6877706721b7436d833d0aca26b43a1816b147e053c50e474383be29ec0a68ab08acb077c5468b73029e2cca19ec7130c0e0ee43ac81df03c60cf41d0856502da429a2b2c1df03c227b42aec14914290cf60ef81e10ab90ce64c6860707721c4c3ac81df03c20ce419e855d82f205cc38c89fe867b1c4c2ff83b10eee1b240f281e1132a0cf42ae88bf02da2504250849914521994511455d874214f418e860707721c4c3ac88c10efa15942ae81e503aa078430883c31122236c82087030e8620b41c0816d12820ad4514438183ca077c4a782b5151d0cf630383b90e261d6446083a10bfe0ec43bb86c907020cf24cac1df03c22a440b68a2a9183077c0f08b12870307940f088bf02da0e044a08a090942199c51448bf83ca077c4a784a109322a3c3328a868743077c0f081e3132a05b44d1433d87420e7c1d185650aba077c0ea81e10c220f0c29e889111b622fc82087030e7e1a0c547816d14510ce638985ff076226343bb86c90c0e0ee43ac81e503be075430883c303c641044ce8339151a25ec5bd89cb16f22ddc3be835d063a14f415a84a1118206fc405433983ca077c0ea8339067a26b40b58ab9157625649288ab6933b07940ea81e103c6289c5228a43129226745208339067a49463be831d0a7a0ad4250880b1183237446087030e7e1a0a877c16b0b5e2aea4d6c1df03c2078c4d6816b1339263630383b90e261d640f281df03c218441e180fd21de49444bd8767056a49523b3c1e1144e181c1dc87130eb22dec2d7835d03be2a342ea83850ef6075430883c3131a202c47d87670d92494c92ad04116ed494e0ea81e3139607944bd860d077e1284416853d0e1e2de24c6c1df151a17541c281e3139607944bd877b0c1a0efc0ea8311063a0c545998b7916421f2c5bb84a10e1e48f436486df16e21d9c5b9852d13191f2e30883c320811e9608187cb0f4943be0ef81e10e3a1c5c877525183be078438a8b1396262a4a927c1e503c20ee41e1827b005a02ca926cc4d17ee1154629524b8ce21cea87cc3db1093211c4248f2d1f0e0ff487c84c0a4930984345873b04c6099439c873d249219c47f052499bee112c6f986451159491e15b827aa48b38fc0de8df6a487175c29041d783b6075c2888152a4831fa40bf523f880a2dd234cc5350d321c0a91ec32b0d6a1c4291dc2c1023548e604180028a0313ec280861295a3021c5685237837a0542809d1fd0ad6404a91ac7e9030548ce22384a51fc148c601383f0a45f16cc238522d911a1ffa915c62909ee22628c3c017230d208e411887305a2130416a922989ae0512913c5e90eed48962d9892f095a46f2525c3cd1495488614b82890791485e0f984c905a1485619a8260a33f11048cf512b894a1a4c8828693176644ac269513f87ba10941fe492f879624ba819c0211e612fc614b8107079205740384b7f87560d248e791c890bb0ddc1a08b7f038d147e00380b2817f02fc30385ff10ba12e42c9859103c2077c1a59032818320a460040bf8182147c22081e503c22fc405f40c1891e147a05fc85d0aaa30cc08e8c33097218342ff81e503be07840f18193066a44fc5f985210a2248647c0893b17fa02fc060829514c944fe61981e103be064c19a84b90c1a17fc2908511242a3e0263cc1e503be450a619cc3300fa020c5fb4c3397e601fc60a451fa41e147a3bcc76920c9147e0f281e10c220f0c28f813720821de45f98c3100fe30542c78c3b0c863f143d78f27105230a49118c1e98530be4600c21105a6294613e90f28ef318441e1851f208207940f0813700fa020c90b8c0917ee163c60986431f8a3c9c9118a1717f9147e222844b10ba0efc1dc83c30762155428f8a5100fa30a43bc8c00985301f4222844b10ba15543bc91d318191de60f281e110a21de2528c60d0bfe18443038c2923a630ca28fc445089618342ff81e503c2184430381e30a3e) (ReplayFast.packedGroup 6 0x78c4c8860d03aa0ee43088607007a00fc20f8fbb145e1d6c4ff85a106a6185441e864b20f21d3210cc1e103ca077c49e860d077e18bc316866d0cd61c3c4f380f313e627f40648c37183e18cc31a90ce842707840ef81e3132214c429e89f7056227f20e0c6a7028105b60f08101020605cc0bc81df0b8e27cc2e480fd12020ee4303866b02da0d4c1a789ff13d21d6c0d4c6b90d5105b6081810102f205cc0ef81e10b9203f42e389f30ce2279c1ba81e3132217144fb82b113fa0c742f681e5127a1f2c4fd82b50f0218340ea8611075218cc66689ef083a00f40ad414783be078c0f08991063a056a081c1e503be18441e18103129e06a408083a1028e265429e81d503be078408189ed0b4605b40e080fd0b92224447788f906720ee430381a10eca1d7c3ac839d0df21d2c46041d98c8a1fca0e0c16d02020e840a389950a7a077c0f0810313da168c0ea81c10bea1f9418e81e5129e183430888bf1506076401e841c83b31f940ad41c18202077c08185c7150e06fe3388262828f05b40ef8103020207840df81c1028e17142e48a8b056203f20b6c1df020618441e1878102d907060ef810303c227b408083a10c1a0efc29b85310a762a245458a83056203f43e58381025e1c3c388923d0dbe1ab45368a7111820d5c18a837f03b104be0ef81e5129e07844f686110c0e022404a812f150906fe0ef81e5129e18441e181a9894205b20a3c10103be078408189ed0b460754448883d0bea23bc7e990230fca051a0b6d041151d051e08081df03c2040c4f681710b460e8419c860d077e051c34b8710828f077c0f2894f03c227b41dc86070f722a4c3ad86ad0d5e2a24536831506aa22fc0d4410383ca0784080816d12821f2c51484a103be040c07e877b037e172c1d083390c1a0efc0ea83b90c0e1d9447c81a10eb223042d088910a7a26540a3871083430ee430391c8828f1a5c47b907911f207540f085a10e9622441ab8537141e1ad4512410383c204040b686110786040c8208a28820706fc0f0810102da0e840a381c103ca07840b689411412031425082b50f0205dc2e583a103aa14f40d088910bea20743e48285020618d40a4820f007e1e6a0d0c1e10c1a07940ef83b90c22181c2d0859d0ab228b4512875b034219ac0798c2f0c6613d420a8a20828f04040f281e102da25042e583a10cda19c451180c70342051c0e0c99502de15720a3c53d028d06860f089030772181c2d0859d145a28940cfc6a70eb5051e0f281e11282128415a87810c1a075430885f50f92040c319803d083a2882080c1470c220f0c92a81e3028e272c1098b790a7a0c7414181e1144e07944bd81df151a0efc0ea83c3056a12840d0810106aa0d640cf8b2115fa174c01e804915ae07d412b41a183be06fc54641018382128415a882d0752068410c81bd0201084e141814703c6272c0f081e512f6077c54683390c1a169c109831906220c5456b8b3316421f2c0b78b7701fa12842ea911d03c6272c0f08a2703be2a340ea86970d6a1abc5b890c90b5214dc82b4283828e18441e1878124a9084e0a3837d0b4e084c0f189cb03c2289c0f2897b03be2a3419c860d077e07541d4903d199a41e41c28ad700921b1c5b882830e210e160a3837d0b4e084c0f2897b06721f2c1cf84a116ed0df60ef8a8d03c20e141be80fd02de2cca2d3c1e1028e289c0ef8a8d0772181c1aa835d16421aec864439f83c6272c0f08a2703be2a3430681d5207a41e488e828316e216a429b81c110590a0e34b86ad219216bc3a5421383ca25ec15a87cb16ed051e19c81e503be07540f089ad050605ac1a88959028e17b42f985ef0a6e14c429e8aaf15622ae410982b101fa0e7c2d3860f1015169e30681df06320c545298a6f0d6a44721cfc60d077e077c47d88f10ec61b2438686970d5a1a6a158c60d077e1b6c387421383be07841b9837914f605bc07e414783be0a0c0b581e512b20d444d681d503c2051c529804905620c6410980fd073e2adc3c085a706e629ec0b786351571169e18c85a6873f07940ef895903aa19943338aa901e6299c24c86e906ea2f243d24213935a0c640f281df02d625641a881d50ef60de42d3414783be0a0c0b581e512b226b419c81d503c20ee43038761028e0e7c188831d062a29ec55c8a6f0f962adc250816f01fa084c36486df1562173c3b188f9112243bc35dc6af0eb5084e30683bf0e1d05be30683bf0dba1c3a0a3c28302d6077c487816f067207840a3837506e60de45338a7b01fa084c3338ab70d762aec33887430e930efc1d883068e871da4671864b0cae3f8479e8cc88d770ee430387590e861d6a0a3c28302d607940ef8959028e183e15a8748828f0a0c0b5876103be0d4419c860d03aa202c478860f14de051c55c911d0d2e1abc877869b8e962aea0a3c28302d6077c3078a6f135a07944ac81d50ec20d4441d87df075222fc3e58ab70346202c43f88f102de0ee430381470eb61a5c35d8aaf0b5206a2307c1d5050605ac3b0835110761f7c4d6860f02b506a60ad81a909ce00fc5d7414785060d440b5833903be07848778abb028e1d2c34d86590d2e29bc3c38a5a917f012c0ad476183be1e043a4c7cb156d183e0ef828302d618441e1860f0f02410455b460f8506077c0b589ad03ca25640258a99007a0b541a8860d03aa)) (q (ReplayFast.packedGroup 6 0x40c080860d077e0ee4308860707860ec462c819f0e26472434586930e4e31543868c51037e2fdc2388081042e03ec0d08b9d0b4628da07dcc5518a61d1407d42178b9617440e0d16b087906fe0f281e110a230fc13182df052a311417d90be81f7314c62a874707620ee41df83c318a2191430681e503c2181c0df80fb17ee214405b8c3f05de493c16f8c490a0e138459241bf83ca07844a2897906ee068e1a090d7106103ee04081e101f628d45b5808f10ba031c7a3906881f731545e581d50df603ec7bc9133188903ee1bb80fa834331540818bcb03ca07540f086110c0e06845fb847116da28dc5d1898506ee0d4437d80fb81f620c41a041a198aa0efc0f281e10772214461f82ef04c6267c16f8671182a2ca4063896c833f077c0f0819701fa31740cf8c5503be07840cb80fd18a604bc081844902e5067e2ff83b10eee03f40ef81e1032e317430383b90eb231640978c4d077e0f0c3468c510ace067c0ef81e1032e03f4629812f189a191408181a10e2e098413288ac8343077c0f0819701fa314c0978c4d0c8a07944bd8f790ece31141538295161d067e07e81df03c2065c62c83bf0762098c14a8c45060e0bec5aa412f888e112c130826504c609f47f08477079a077c0f0819701fa314c338866f052a06846228c5d025e188c0b98c550c4e189461f8c49045a401a0b9c643141504be321812f14163152097c3bf07720f0c1d886890d1a3164628850f211d04060cf8101037e3f82080c1df03c2065c07e810308920402081cc4d18a607940f0844b249a113c05b8851249e3122080c1df03c2065c07e810118a63134322873d11590406080812f06a2067c3ae81730206077c0f0819701fa314c5e5860d077e07540f1876918b21ce4345870d18aa1be4340867f157226c456285a30c963f1446486d520e20dcc18885c50a6220b2097c19f02e6077c0f0819701fa18341df876918b204bc39c868b0e1a315437c8a90825f068c0b9819f0ed2077c0f2894f0206040407e81e1032e18341df83b90c0e1d6c393870f152218cc31a8a83149a069c5fb8095025e2a120d3c60d03ca07843088137082904be0ef81e5129e18443038089012604bc23a8a55145e189410b86c2834705cc0cf87690206077c0f2894f094219f41c081e313462a340f0819701fa314c30683bf077218443038c4d03461d6c3878a91063a14f43198a8303822a142388089034d07060ef8423089e2a1c624866b145d069e0ef81e5129e078c4d1860d0c220c6c20e41a381fa077c0f08197189a05cc0cf8769020607944a784a102022a342d181e31346314c5e5860d077e07541dc86110c0e0f0c1d88a930e720d7432b86930d162a14628870d08e2157c54880890a7a40a20cfc1a102e7077c0f0819701fa317462981730e7e315408186570bfe184430383b10da2068c546890b150a297438a819f1529068e2ff81df0c22181c1d887190e2e243c5528a67157a067e3bb866d0ce21a2431186251fc211aa0b9c1df03c2065c07e8c5318ba190c30383b90eb2040c0808bcb15762a4c2d1871d06a22b1c0b9833b03be07944ae82b503aa0ea40d181a701260254456417383c6077c4d98311063a2a040b78ac482db09f40f281df08ee05ca081c3c30c22077c30383b902061d6407e81e1032e31748208a8f156e1c64560410383be05b40d081030cce19c45554103834205b40ef810314c619945344103834205b408080fd03be07841dc860703c6067c3e5891115562b0433581030eb5067e3b481df03c2065c5e5860d077e07940ea81e30e7a16bc1ae87390d161c340e08665150e26a44aa819f155907061ae85af03ca077c0ea81e3135e2a3c4ad8abf033f0dd4153831d21ae0ea20b6c0fd03be07840cb83b90c0e05b48e486110786410423b81e503be256c0cf8a6902e703cc0b9419f8c0e0ee40ef8ac10eb624440f181e10cda040a0b6c73d0e6e11dc38980fd03be07840cb860d077e07943b48c590e721a2c386816d182a03cc33382a1188a1d2417d8a7c82db077c0f0819701fa04045e581e5033e05b44a78a8f0192199c52e419f83ca077c4ac8ab70cce1ba20b6c35d0b5e077c0ea81e30b8e05b40cf84990432199c4d081c114d508661ae85af03be07540f189af157e070629e883d1fa606920cfc1e503be2534333895a82db0d741ba83f50fe220bc1a0410183c207940ef893d01fa065c1dc8607020227fc3ac81a102da19b433589e701e627cc0b9c0c9182905b630383b90eb607840ef890103c6040e0d481c08203077c0f089f913da065c07e860d077e1cf438c8c5d0e6e1da439c8c590d161c3462a86f913f903f630683bf03ca077c0ea81e10772181c0f183390202040c0bc8173132224f43e589fb0f0212840b6819f01fa06841bc87590eca27fc47b901d0b420d4c83c87ab0e9614f434b871113f9067e080810302f205cc109816d03c207940ef893d0f9627ec250878102f60ce430683bf03aa0ee4303819f0d921da43ac8ce313fe16841a98659107a20fc52d907911aa1d2c34b871113fa18d488d89e30f0e27a20cfc219042607840ef890103c6264430685ff077e0ee430383b10eee1c3c4fe831d0c6627bc14182850b4216744ff819f13e90a1610981e103ca077c49e84a10f02078c4c881d5201e20fa141c1e103ca077c49e84a10f02) (ReplayFast.packedGroup 6 0x1bee32286ba8dd30be485f4429885210b42d046e785e214241c046e38c8a113c30a884b07c20f6c00082ad07f22df2370c40520b91b7e36f86470c86386a36fce210c8a38ba36ec6151f823eca36dc5670c8e3e22368c22d080a275a363c6430d771ebc17c86b98f423d3452882108d6b078c0f081408d5f38a43218e228d5b1ebc40381f304ca0984354c3351eb51a9e19a8265194d194e32982608d37135c43446998eba1c82341c2610d03441c1a6466787a218aa2e8c6190ba2111a332c40710920f7a32bc61916b60982325d00d064a0c1231ac27722c918ce19f856b1f01183e23386128be7165406345ed85be17b22f7cf8d038917b619f856b1f1d17562c4910b0ba3119c5f545cb827a3fcc0a245c58aaa16ae22584468b5309c4145825e8b4f144425f887110de3cb479b83e121ee10022d1c5b51585168643a84c083bb021446140fd83ba03f22cdc08523f106a60d48be4855b19145b2426d855a09b2239c24308e5166600e90e08abb0f2c912428da2920a32298c3cb237912661e591ba88bb00a48804449810a2cea20fc0c70ea5076e0ed884283f71a340fd441780fa44c21fac0312219087e148821e87d30a1c8a543e78042436a1e3c62517750e8601c87ce84a718940188505205d094612983bd04a10e7e29e91f2873b00a44754385a2c646621c0c68f1fb90dfe347912686fb0a548b84377871e20d21bac399244d0dce1cc91ee86bb0cc48874359879647321abc4b722250d461c691d0867716fc88a43398c523eda18ec5c30b550c6e8918640860f1384158cc750a1e2cba150c5550a121352142c017081e0f7a141c36f0b761d62109c405218507ee27a84d1000e40ba0eac3af077a0c120d3c5a508b905be2cd85f70b31051e28c83fe8263185c22f83f30203129c2224049818e077c0f089f9020207ec0ef81e1042604c44ff877d0b42079449e89f3093207542e385f50fca05bc4fe814703be078c0f0899103ca24f4480803d0092012c4f189ef0c1a0efc30883c304ae095420f86291fe905be0ef81e303c205bc4c8410183be07844fc80c7026227fc2d081e3132207ec08089fd02df05bc15881a683f7077c0f081e3132217fc1d8872d0eee1b8437181a793ee05344f5410183be07844fc80c7026227fc33589010c460404364866513f61e0410981e5127a07541dc86110c0e0f0c319863513de278c0fd89f70b8a03f432c865713ca27c40fb827b07ca069c23541fb8c1a17fc29341318772181c3948758820307840f281df127a19944fd84a10426183430886330c6a27bc4f181fb11b222ec0808657026227c20fdc1df03c607844c8831d0d32446c38189f513d21a5c1f381fb0c5504060f081e503be24f4332810113f509b604b826c8433056c27390230fb9085e3bb820b8d123f9a0dfc2df0f3a12fa0d2c89711161a920d1c50f1669068620a8072833f18c4311416d906623c2097c1e503be2aa44c480c51631040e2478fe082030ad434140fd856a128444940fb989218343089203082e082a063c449033e03ec0ef81e1032e03f4629812f189a1914081810103ca068461f885117ee02040d281bf18ba1ce439e8663115e22d47938863087a10ec063894512f2168c1bb81a2818f11dc0ef80c702da30541e39210837f077c0f0819701fa067c0978103189a0efc1dc83c3076206fc1e789270ace31420dfc1df03c2065c07e812f0206068461f8c53189a19144568713033e03ec0ef81e1032e03f4097810318a617fc1d8873f043231543bb86271fcd069607e81df03c2065c0978c4d03ca21445fb8081033e314c3228103020217fc1dc8607005e085c0df894512f2260c2d18351034a0ddc3f8882f0292052c1a0897113021c4c38e87190dce1d644c74217833e077c0f0819701fa04bc081810103c627244e9899906ee168c10b81a386a2068a10bc3b90c0e078c38987190eb227520dfc22903ca078c0248bd700e200d460a814b167506860f3819f01f6077c0f0819701fa04bc08181a10e7231740df8c49249e2bfc580871915f506fe07e81df03c2065c07d81a10e7231740cf8c53025e31343228103037e085c3318219968e1c5438b8b68842f077c0f0819701fa314c0978c4d0c8a03ec0d087390bfe0ec43bb87fd0c5a40dc1148adb045a2f5c62282951ffd06fe00e81e503c622d445b884b100e0f7481b8403045201e490141a183ce067c0ef81e1032e03f4629812f189a191408181e30e7a198c45a88b71096201c0d08c49003a2fd450181f28343493c130419f81f6077c0f0819701fa04bc1dc86110c0e11ac1e5819f0c4a068462e91c90c4619b413141a18c0e04bc308846b033e0784238802d03ca02c413281df032e03f46298851187e03ec626864507721c4c3ac81a10ffa07940f081e303da07cc114801517ae01c42828009027d068631282d50a0a1b120cfc1e10c22181c097847108d600b40f280b104ca077c0cb80fd18a6214407d8c4d0c8a040c1dc875b18aa1ce462e873f0cc622dc4598807112a315461f83bf03ca07841dc81e305de0b7c5098b23137e25b41a886cd0d4a1a8c02483e881f7077c0f0819701fa04bc0818c4d18a60efc0f283b90c22181c1e183b101f61a3c34486910eb2317462a8c510e7e159c5ce847110a230fc1778b2a81f7077c0f0819701fa314c0978c4d0c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x186417e8cd502ae0cd40bc88871c892a4605d834b24952a3e30b91c09517112c50a83dc950f112c5474a6d85e2055a519c5111f52283a4dfd14710fd262643f824f075e0a248a8487f8c2e0a4c1d983a122c207e23f8c8070e1320a490b467f9fee461a327c48f1465156607f8553891e3f84004899f0536449407a44e7a3d603fa251c223044e0c8412b41bf89c206fa1fac40f241908d60398071080608a45ae40ff8012186c1fa8625023e416407f8e0f1bea101411a844b08c22a4c1098a3d108e11dc7968147146a389a11ac11f01fe0fd43128e0f080a388c6fa8445150e11dc4df8d0c81ff002430d9059023e0fd4312870914da384428887f11312112c54980ff1a1208dc2068adb141e213c79688890c9e3f1207fc82f0c4a1444004861b20b237847088c271846309408f8697007a03fc7f08a350aaa160c2928e150986183c17e887109fe057c79688c9141e1b5c20186f70aa503fe2258511011211dc245913d080228a43078559109e214c29584e711122a2c43f867f08121f2431f84a3046a03fa545d13d14522a262b08559209d26261fa862514da14445438989081a3422536c3f50e122936542844b152105d64388f81203605d40ab49bf846e29341fe47098c4a30646f88a8b0a2210141ff898910aa119c7a58f870c6a16a426185551fc249245bf848b066a0f2430782d319aa1c2417888eb1bf50fd61fa811f151238945368df51a1a0b7c851801508ee08dc20689be9513199c1fa8aa5150a11947098d0905be005428887f103e607c4132822b15112aa62aa8a82954b288c6f84a938c4a2a4c7078e111bc2385c54cc5110c8623a2549ca931bea1abc54ad07304252a4e5458a91880a2a3e50a8212951b0bc44bb4a8b9bee37f42888a0c9513097c14a8dfe950f0fd431280090c2e111423b811f150a37d47118e0f080a0ff44278a13045208b48b48e02950b111c2aa8445150711dc89e4a7d8aee184a538c33f0c863d3a1fac009000e29c40838a2d088e11140598487208a0fd43154a71945a29c253dc20f1ed21d22538c11f0012186c82c8447088a15542ec847714e229bc540806b14fa29ec3098de51c4a37d42bb8e290d5e0cfc7ad406b8246049c09b806b24612a0627e8a6894fb00240038113094e01ca53dc445088e047c2aa8477144629c689e8a6c831b0024220818d01dd29be003924f130529b63338e0e94d70cfc3218f5a94d3104c9184a1194222b6a531c237081a284c4278a0e94bb19143d74a5b8a2222b2518c44b1461193e327863e94ab101c2708a1c94a7101c1fe4a4d9426213a2d0c569010e1682522c5110ad23eaa521c511148319145684a3d880a3fdc1094a3b845a08dc69e4a3790821ce251ac6170ed246fc3bc4a338c2e0a6c2d48a4e9463100c1f84a2d88ca18aa40ec511103928ae14d825e9453144483a4a279f420a12512cfe1088a1554225914494471444851846508ee20742234a2185363d0a43ac8750389232e28888ca943b0f7c50ad083141d284e2028f5d1e6e222481b8a118426196c31f4a0f8a220ffa3f8c7ff100a3cb43f84a0d8c8648fa505ce050c86382a355c6ab0e6928262fb86010a41281e29092430bbe3f82502c3c92086183429049dd8c2e27544ee49fd835604fa4fdc64520e527e630185b9220527d670384e11c0527ce0588b07017127be1778369027d27b6195871093d70ca48c149d7881e08dc4eb498383c20794058436786d20d9c4c183b706d20d9c08c80b093d3222c44b49e78f6e20124f1c31f06be0bba4eec00923fe0bba4eac36706be09824e9c329027d272e258846a93931cfc391480183e6198c4478800834b190c39f81a4937f07c44d9c5fd07f926c61678a47104209947938bcf04bd26be14583c891d7186430b88ea935b32744d4cf7f097d268e837908c934306dc05c499d9726265658f8a489323021c44987f310b2213489f498f805206d413b80b0931b101c5d74989888e11142aa847709863e9c1fd498588d6440a4c1c0b9096202c24c0c0090c2e23ec14a85a9044e098c4bdc3870791183e230860e92f31be44ee496d8a3229224b0c645080e2d8a4aecfe1246644a24adc7690e65255630b81d306e60e5433d494f8bba073a4a4c03721a125161ca81d29283078c0f0813c92230aec08c490b85a608a4481c2f10441200e0f890bd100524062da875491f70a548bd48f9880e2f5247bc29504c6097c19a826511e30b7c65345c58b8a1302477caf90d4923ae3b486ec91bb15a421e48db866a3d5a46cc805104e230e46181f08cbb186430b86f10dda15142f08520837f0b7c00e84bf037e21bc7ae8f3703e6197484648c384523d1416748c18ed2174245fc50f168122ee13e80ba916f15dc22348b38b6216e42234437889e10da457c22d109122b644988791145224e0438002912308b4657484985fe083c63e8a48908715f4293483b85be327241acf271e5520ce0148142905f12142308444905b213c1ff481d8aaa3eaa405cfc10fe33e343eec4010f9f11dc4b447b99fee0f7a3d2d08307fd1e761158ad9041a1d9e13290b8860f101418347658b12442c8958fe08ec71bdc1bf4761870218d48ec837e8ebf406c0aa47538ad2021c7a4474b885613023a4c2df21991d1e08f90548e8b2e5c21e47439f82212c89f4729810e22f2386c8ed07bd) (q (ReplayFast.packedGroup 6 0x2bde3a48f69156d01ae851812b08ca111c2ec862914de18945958ea5045a00546af8a8100d6184c8228ab711662bdc0a0880904ca0b547ae81ec94fb0dec31480ff14fa2cbe08e8e3c94fb03fc1bd86290c4a1d9c5b190a308ca111c2ec812b14de0034004801520b239ac68f8981150229f45974b7b8c861ae24d8c7bf01a91d9e1bd90a308ca111c2ec86250c52139c095847714de001c3b3923910b20ff420183f1116613f4309476781fe0dec85184650c5204ac5378b7b023a38f473582df0fe226042d487af1c96190c4d882fb1ce21d9c7374b7b86f6189407f8b6296f3060c3f68826945b1be428c82fd13c1139e51684e696ef209c1684b739fd60ff25b8c5891fc12db62028b6b9f82212c5b4c3fd21ee47525b2c51905fa44ba5b1c11d1cd90dee08f837a96b709540ff4b3b8a32055a59ac15902a12c4e3df80d286f72cd413a825f04fa03fc1bd9097066a32944c08c771d711d56003827513060d6c083898f244104a613a800705760ae4428812903fd1566003827513060fa42ac89f3025206d40ff8241079115661ad91e916850dee2ac8b3b023a2d6c59a80ff000e09d44c18981212e097c13e829b1fde0cd457b91070b522d8c5b28b13002e31dc0038275130634f420281bd0eaa18d41bd47559d9a09d40038755069a3b4c174898f0e7e07fc0368a9e96cb31dc7014b13880a2c4a5b1cc771c951ae635c87ae96b703fc7528b2b16ab09d484b825f066a3e5a5a3c3351e992cee0f38b358ab218aa599c2df160d26c616f89b0965f392c73882f905be190c85f4b2b99a226047674b298b1e3f82382c6190c2e1c143754b2185f22c661158f6503e119fe203867e8ab3189c2ac80bd105e189c07f800d001216a4820811f20b22c6471e8c711d1e3a8c4c08405037a3a0c17c8afd1d522c8423b8fe1146a253c7538b258a4a0c2c591c51921f52c8630b912f1252146413e8a851d4d2c6607f811f0012003482c85a9105e2c646528eeb1cae26040de8eb905f22adc57e88111de21f5c3b381570a323bba58cc0ff003a10145808b130f42313c55b89811c952c4e0419239175e2164587c44b21ea0ff2583c805104e485a580c40510b2213457fc3fd21ee084a57ec64321292a462c78a9095f72adc1168a1310112aee0418fb3037a2aea095c465000e04aa57cc6f70c812bde0038467088e16dc05c4ad7801226fa503c617091e267c14d8fe10e5e19ea405cfbb0cad1d9e8208617146a1da423b867504fa0a648458761215a204232bc22d100a2044104c1ef03871d9c84540ff81fe230441381c30c52082413a909704be0cd414d82951bfe0be4169464f800e08c63d78fc7105208a457b82d08387082407f8629001a002428888c1104e185432781c31cb2020c0de89690461193e46088270a2203fc104800d0012190c0e1823184ea425c12f8335052a18a431382d319aa0be47238ebf1d82020c0de86568257129c25583f1025604da07fc82f0462193c07f4231944608c23cfca8114f90a968e7834c8503202c4084231918220442888009001a4164417820904623a4472c81bd156e2be475d427f870223ac2a18a06846300244608827102214440069059105e08240448ad7037a2a4c57c828105f2083c10882cf05a608b41528233046209fc1a78c6718c61e7c1d44af98c2e16a48208af8850314441048009001a416446088110c2a2b5c5498643105e12e463d8ec115f611dc89e85551cfe111c00a828095f702f47f08a35129e1494185852ba1f63afa140c0830a2211dc2458fb30c1e214c42a852b1fc61f541404af98012488c14a8477044e0bc48974ad7989238e44c08e47156f08b455b49818c2e00244c0829515ab089c190822291831444405470990de21e47ae87088caf1da446085550aee130c32b8873066a48d2563cb8710412b167d98157158303441084969867e404a40dc1570fc31f5480d885510e21f722e8c10701610dee1e4835b8496477a11ec4771f6508262888405141e21547c38969080a283c42a8f87041214441bd923f146612fc2aa84e115822b142b58627091e17447194209957e005c000851106f6079c044881b16fa1f0c3ec8615080a283c51988550aaa3e1c7f084bf08ee138426c8ac1158a06f4897815301b2035418882a702b6174c3f084a106b644dc104823c958b3f843138e730c8639ec2e8c27520621742560c00d0012070a55fcabf08ee3f842aa840514652afe7d9913d109e155479b8abd888e101483b481b8a22216443c91f110352aee7f480d4950b1da433a437b950a0dec5164ab98a222a4c00b808309b20f5c5078a3310a621542aa8fe30faa3f8423b8280956f0be41074aaf82b20552556d08121192aae1808226954b054c0ab831102b52a4e0418a8b80062a1e42c88790fb90dee202837a90371f3c1fd446180120fec42988551fc61f5406c8ad502ad0dee2258559017a185c0068009150e2a2c000801721f213642888a0f14662df442988550aaa209c46786151fc61f547c38fe108ee41641bd9245225e036417882f904fa089c742437b801200342aa8fe120b2122c23b851108c2190c54982811c8630fc68b85a90c1e41040af87051c8a16a47f0848b08ce185c00480070ed22dfc3b0867523ee0ddc4754281837a44bc06c80d502a60dec17982f9054e056c40d82809527) (ReplayFast.packedGroup 6 0x9d4202825f12fe1d546f2464f96ba04747f9844f0c8a189c2028275212e25fc12f83351bd209f456b864f1c9d3fce313806b1cca1f845bf4feb81023efe00d8f9698533f045074b5d80d630a45ae811d1c763e866c286451e9d3e5e2028bae9e9f02045b6c01b0fe52d76614811d152a00740358d8b08b609a42028b5d045a0dec5b64c2980d630a408e8e3b0c8a113c7a746e389c21b8a7a7c06b1c7610144bf86bb18b930a608e8a95080a00740358c4d023e39845078fc10cae26047244b7f823e398254ac645089e2a525b6cde315ae3922583cd9f0c5236da503cb7f1c7d09fe31386251c7101ae08f806a81831e8406041d59d221894755406b960e0754035800916da30a413f807f00fa3e5c3148f4f1cad09fe03581d5160e2db46148f970c523bac7d080131a92047472b8ab91d720be457e8c631de21f5c503827f1c1e3bbc59dc1bd16753e860ea86291f762ae46338eb89f2f07545838ea3023a38f47cb8df51fd20be457e8a071d513e5e58381d5023a38f4751806b037a04ac74182f915fa3aa463187d702ae142428c8ea70c97192c1c04c299b6a18a46ce4b6d9f7e3fac03f807d1fe6006c5b68615104e20440ea8fa118523e5a7d0c40500360f440ea806b10fe190c4238f2d07fa11dc7f084450b6611d42588ff71f4237927fbc461031a38a27f9cfbf00363fac5b68827102201f458381d518523fa27f5cfbf16d3006c5b44fe99d062b5c6fa4fbf960e07540358d9d1b923efc5b48b6d0c2a190c6e78a0708c235ec7e9c0831b193efe03581d5160e36742028dc91f7e005c67c811d1b1a3f4c6d482f915fa373c13f8dcd0df214644efc9df028d3f4e03581d5160e2ae46ce4f139e26189c7514b6980062da27dfc06b03aa2c1c7df8fdd00363f4a7eecfdd1d4a18a47764fdd8c4e18947474fd383aa2c1c0358fbf16d2000c03f811d1c7a189c7364b69880a21644268b689f7f372c3138d9c9f6f18946db4fa79dd618947894fa1940e39c27cbcecd15ae388a7a2c5e703a12d8e7dd8b328f5b11dc3d64b07823e2d8c57b8f4500320b7c0ea8b071f7601fc03e8f689e8b079c0ea806b1e893d3e1e08e0e96c73d3c0ea806b1f2e00645b18fbb1f412d8e03581d51f2e01fc7d3862516c53e9e08e8e569f4301ac0ea8f4f03ce204455b8fa102563b3a7d0c62502563ae27cbcdcb0c4a36d27bfc11f1b193d3e00e8f4f16da2c04001807f00fa20440ea8ab71ed3047c08e8de515ae392a7afcfbb160d3d3e00e8b6d102207540358ab703ce047c7a2c12b1b5133263b4873a97cb118c5f54b7f8c523962598c07d1bb92a4e1168fbf2115075625c81d494db13840e24a3780fe000a460ca0f1f4e07123f0c4050f3f1444273c4e11661075663e81d484ff00240038a0704fe4034182832106b605748fd41d583aa2a4c3cf811d0c52185c004851109ce006c0098ebb1cb2352c56b87e10486384411281bd14d91e7e54981d5023a230430a864309ce006c00985110c52185c3cf8a07146e1f8455c8dff037a055c17882fd04fe3afa55cc61700122dfa51bce471746346a3cfcd5117463b02273c6290c4e01ac30b800909ce2dfc6d244e78a220474035840507fe21547c381c509c2364455c879e88c3189c30c858f21b20d2c2238273146d075654984e708c231f40ea464b8c960dfa0eac11d09ce01ac66486251e8a139c035812b1d0a3a1c5f2851111823a2c41388cf03aa09fc47a8e8883ab0bc480681d505a60c1419a83b521493d160958e36999301ac0958e7e97cb15ac19f87958c861e544e4412b8c2e00240954461800201ac30b801b080a04746c2851118fa28cc5f28d970aaa06f47f0847708c12a4e55f8cc90c522a4c08e8c7d14fa01fc03e8e219c8e2b5c6f04a9380d604746c4851118fa2a4c6d28ad71aed3326273811d199231f453e807f00fa3172664c06b1b0a144463e8a9317c90f064cf829b091e0f0263ec8c118cf0be4631c811104e300262ece3715ae377262ace7f15ae37c261ac45b00fe2eba5f2cd7315ae365a5e5c6271b3d2f2683b844697770b0c8204ba3852a40525cbcfa30006112c43c8c35088d2dfe14a825f03ee088a273c4e7003a00645bf88c100d618544138811100a185c0048b971ba22adc16f8f571b562e76167833505e22e8a5cbc643104e20445cb82df1eae1d245c982cf066a0bc45ce4ba384c2089413282290d992e768998db104fe36ba5cbc1e70c2e002455b812b1b592dfe03581e70c2e002431288c110222adc0958da494df3d7c16844e789ce29bc31288c11022209c6148b3316fd29be4608811104e30a45374b7f96fe01ac3cf8b878a222a4a537ca6f16ff01fc53e4b2b8ed20a5456e4a7d8a222a2a537c06b149a36942888ad7152635da43fc45b23a91e7e6d68ad71afd1d9e03f8fba89cf0474273862500d614444608a8b166618546c88e730c8601f473d8a071bd1139e035851111822a2c32b8a4d1b123124723807d10fe37821bdc07d175d04ae14a88fb04be088c07fc2bf04f501ae08f80ff06f6428c23286250c52139c095876708ee29bc30b8a7d00d61e7c75189810b523a0c82081bd145a0be47538afd225e3aa4284876907021d841c786748f3f03fc1bd90a308ca111c2ec862902561d9c0358a7d14de00544c082df0f3e29c457b8ecc8f3f2bdc69e879f1da5))) (q (ReplayFast.packedGroup 6 0x86429b8fc10fae3e347d98157098611f42b3842f15a23d341d3885c8a6f209c16982d7866a44ca10cc511010a11fc44f882514523eac42a80150b3a1f547a58155059e14dc16b821889cb185c0048976890717e40e9431984ce01ac18c88d4868311dc07a431996fe1444035826709ca0d0476286e30e920be435d80151042209c796901b1e4e3e341ff8155041e07148fe85330632056c32487da86832dfc288806b04ce139430b800910d61f5c56b855a84cf197c24186451ec23e1c13388310f5e224c00c8615010e2e347ad833505be42fc1788fc51e5a201c3e186e90c2e0024003826104c6099415b827d0d9a0d041148225023e32247018da91a7a262613b8bf0906314444514637823e047472542678cbe120c13386451eb60cd47e28f2d0f5e1f0c16f90bf0dd21fc4131800104fa3da41a0c47f113e053c06c42678c8a0b7c85f82f305ea3f14796889b111e3d847c387af100e1f647ad8511141e130c7d9889f081610342b3855f084618dc133834110ba20c456981528c6f18dc366443b810e185c004800708fe06f421d80d501b2112c07b827d04be098c8bd822704460afc13d8321209602ca415c11d023e395a241c65f15ee079c03584831056047c761482b823e01ac65d812a8907120c00a80190cbe0b7c6728a7115ee079c0358009000e12e44ee8c811b4e3b2c69d8635105638040838b9d1f82283c20183e700ea05744c44b9d904e2e72415caf705be29c47658c8318fe144425c81bd173a20844138f2d20363e345078fb302ae054c0e2840b08121204179815b09be20aa5cec2df0d2e18647ab82cf17260cd41788ec907021da4504875b0e69277632f86b583ce1a5c4ee886b1f1a071426b86b502552b5e0de8a8d02ad21ae16f8617001220144138b9d1ead120e672865f15ee01ac5998fc10fae3e347dd90630906047c7618ad71c31120e2888a0f1f66130c2058409081a171c0bb848302ae054c43582f3201d339632f8af703ce01ac08e8c4d02563922669c11d1ca9333e23f807a8efb253c7f783730e75197e0948ccf0cbe19140f387af0f422adc3be8625023e33440958ece8efb04a432f811f194a04ac75c465f8c8a14445688f6111363f143c0877d1f0e223c796865f0986108c7d94ccf825201ac5bf8ccf0c4a3fca667c11f1dc12dfe03581e70a22333c3128cc1023a04ac7328b7f1d8d333e28881e7025201ac650811d1caa04ac75b8b7f85f22adc0608c63101e21e43eb8f4b098626060ab817905a504ae4c0812a95a314443d78f611f8a2d043ec8f871e5a075c2618a0f1f66171c2ce840b0812413a4c8c47f15a11d562708b408ac704745bf44e5823a398a154c405141d04a64c88563002e006c00e8001025213943f08c35080a01ac46a811f1b92357413a825f04fa1d54711847f055130d608f8ea29443101446044e58ac6007409484e5023e3c4a272c1290ac600742028991146615a403584e51d3526462b1801b003a04a44c884050f3e047c08e8e6a9323264408e8e729323003400486271796416471f416d82da0d022b1c1290ac6101408f811d144226447354a21823e04a42b1806b1dfd235608f8efe8ac704a42b184050a2228cc2ac8435247d205628881c511563e3421486148c9f14448334563880a01ac08e8e630dc615640418ec50ab72b5c70d4559902a283a272c06b0c4e1f8478344799bea34bc5108d9c8253156400d864f0252021c22786450c32185c46a8627080a48fc30a88970f5e3cf4156897f0a12212c44488290aaa158c2b4855b0ada11dc23c83db09ae14b426684e5186a373c6bd851905363f5c6e64c35800e09d484b833505a20b5434e90d503fd13962728cd3199e409246ac559003a193c0948087089e191430c8405247e185479e897f0a12212c2aa856907b6339435d8fe89163021c2b488b111a9285623f82ac91ab138486245598c9e04a41cfc08703b104a61cf801b025201ac2ac811f080a1e7c6df439f8c9e01ac2ac839f023e23543718f971b7d23560358a151d850e7e55c839e8ab30e7c094806b04ea425c12f833504fa156408f8c770fc23b0a2acc275220e2b5c2ac439f82521a5c33341298c9e01ac00388d50c4e3304202839f0036005c6e18d5704ea047c1ad825f220e3c040948a33079215ac31a8f0e873f189c202806b023e3c042888a0f247e3f041cf48d580d6235461a801d0036366a7cbc45b00fe3e5a61ac8d5080a193c0358ff7186a366a7fbc64f00d63fdc095811f1b7e3b0c801c07f10153fde327812b0dc62856202806b1b4e285443f4ff3823e3c027bfc19d02fd2bee37b88ea91ab235457d4b7d823e3a6257dc06b023e3a6465d898115f63b0a46ac06b11aa000400e8c6b0a222df44c08c671d0123563278c01080a30a41cf4457a1d63d0a1cfc8a7104e101450a83df07ba136426e84570c9a18ec3bf8511141e28cc42a88590ac21f5400181d702ee05ec41f815319aa23541cf4c01880a2d7661486148dc7144417c80c118c621e43eb8fbb098605dc0ab464f96ba189c08e864f180219142278ff30dc6185442591d500363dfa7f9cfeb1b2130063278b5d023a01ac6c5801b080a21fc423884d10963cb479388290c2a190c7348ab91c9230041ff82f105f614241c08e668c9f2d7408e8ff30c8a113c32786151096461c371811f1a3e) (q (ReplayFast.packedGroup 6 0x452e288911b8c2a2d047e0911aa28b46ac6d85137803a44c628885ed0dc644c44568ecaa26314442f68a872472154c705470994da0b7c38445ed8bda44ae0b391288bdb17b419f856b00d600347c985112432130c43c8b972256082c83bd0771d1144ae035801d112648e4649c00d04163b242a98e08972f006c51b45ed8bda0cfc2b5806b0a22486464984e11802191c321913d08ee3b142a98b97088a112c8e98969037a40f46f74c93a43201ac8958e871926006c8d58dac8bdb0cfc2b5801d0bda44ae288921920ce021c0418ec70aa6381a4e4c643139144a600488fb052a18bc1319129044d067e344819e9f270bf47c95129870e0d32893c2fd0a261c7288dc3d7141d436e2b480871f12436c79e42098f420822546c62f1519445e2ca8446a22b3c9c7ae82089093144c4244b97803601fc5cb511386860982887c2c502314436132887b90f609827b3c2d504523d9a880c00d2046400480e50f9802e34d287ac51305fa2fa483387d51e96055c0bc8cd4a1df003480050eb823a363a873cb0323cd41be28984bf05f241ba871c4511b55436e1ec87f2a1af3a643238ea8a1ab021c0418e18a1a301fc0418d7aa19b06f40c150c98a7a076a862c14d00ad36566c586471b2942f673280851bd142e6840864720392be616a8af90d8517b627085eca15b13847c445f38762181c1dc834d0be5429e2b48eca9ecb3d940f7449f893e1c0a549c26504fa2a4a104c22d04113e9e17e8fa6a14b0be417e8ed0a12b0b7c736504b823e0474737471d810606f48258be88db3130c38e86d8a11f047473e508d8ad60cfc4eec083037a27745f45081823a39ea523c2d5148d41e608e8e52a06333148185077992e46ac6d7506f90e221e47938829041e323464e476780361d9a573c6f715cd415e08e8e50a0971f540ab5043867e3e925c0c4e1170140f660f91ab1ae940de5ed91ab19e540c68d58dc4a05302046c349a98a2626a466a42b7a2920ada812c27516b1408e08e8e68a03b0474732500f823a399a35fc11d1c890a0e14186bea0130f24910834704b50ade8c99015048642241128203056e0e3c8ff83c8a00f439c1074ff7a3fe01727ebcc812356369a7c1cf831fad3fce0de88609fd316fc23a4fdda35609d44c14fd785f242fc646820e9f7b1b1435e832b223d3eae88f86c29f4f0be47284f97914e18ea7b4c2f910f93cfe247829b222e03c2794c2631c430cd41694ce59f76319a66ec2f91629334e13a887b212d317600d8d9c98ab0be44cb4c35803a1fca5f8c2650126097c13e80d2973b047471b4b81823a39025bccb7905a51d2e000884b1f1a1d2c1f04b7f8b1e111a599c2df0fe1237646e8b32965f01fc6bc4ad79022083a569c45b00fa3e8a568c36f0e692ae608380b294e3020c5d747b18ad21ec24eec7eb0305262623b80d890f7097c19a887a91af144c17e88d7149125b67c688ce8b8b17141f048dd90963e342e2908c91ab0cd466a487389920b4a437c2690f7917d632285f48fb7021c2b486451e7d1f2604388dc8d0b39643128e728beb113c4584325864a1c4221dc38b03a110c630c877c820b0a9c08287c90be90c6628890e2843311fc5c0889e825714443f986151f823e34094cfb30862130a035c129025601ac10c86290631086610c806b025630d2186c509113d01ae08f830d0c5204ac10c806b1d32191430a86bb0dca218c7418fe908762cba325c25f0cea14de33d84cb85863372186c30d025604a455c84cb0c8a1aec3ed44cb82520c3455c8537025601ac7708eb702420be472a8afd01823ba446884cb12da3b9a265c62700d62ae43b486850d6a132c325485d8692098a35ac61917d51a1630b85f70c062a3c3348f29092514de09482190256047c7ee430d80d608640948e8d0c8a0864094812b1d1e048471c806b1d1a1aec30a8e7f18aa1b94431843a84cf1de451a86850d0d04ae10c830d00d6099c3148c731d3614dc0958e8484cf04a410c830d00d63b8c29b82670ad244f423f885d18a9099e10c830d0252281c0358ee30a2214dc13386470d6a217655c8eba8d6b39fc8b38e96861b2174435885d0d6a18943148511043201ac6348c6d1d3a21bc1868e8090df086435a806b0c5231ac095485d8d6a18a4288821910ba191435d86151f82227c08e8c5c90bb1ad4314821900d6047471d46b58d6a2174435c6451195217635a8511043204a40358e8d1946327c3138ee510ba3adc186c2f90182318c42c88790fae3ecc50781c50986055c204840b09be15840de830d0f552176094806b04322ae474646b58a221ad432286bb04cf04a430a8fc1113e099a35ac12900d6334a1d3c265066a4212133c11d1c41086610c826702521ad41d38af7023e3b323edc11f1d711ad610c826703ce047c665812a874f047c7d34319823e3baa10cc5110632099c004800704320e9c29b8649010e20c42b4886f10f2419c7d58f5d1052006400a847f1eae0cd4130826304ca0adc3668229191e36ac69f89891c09197e08e8e468c93047472643a78d6a0866288831904ce04a410c8537074e021c418856910e63eac3f4847708fe156c14d800904c603d419a8fbc8ab7381c3128dfe8a6f144417c86bb0182216443c8fb309cb10bc26143a79842189475d4219863208644188f8d09ca0bc429b42198a220c6409484e505e2) (ReplayFast.packedGroup 6 0x3712165c511080a28cc15488550faa3d2c4c082f910b22e5c2b488c109ae076c0928e811b4e00740148ba70ab10a9e1658f5e83b714440928337080a0aa4460879f1466213c42a885909b205d42aa8f370faa3d2c5cb8abd13020004008801705e61f945ce8aba83af075c28881bd054e054c552847b03b61f7c31d8781107d2e7615488550faa214c7f1884f11123cdc20281251fc2423c23b8037054e33b48128d1095770cdc202879f118213640ba8a330aaa0aa442c8b970a22213c79b8abd0002007400b88550faa3d2c4c082f3024a00443f282a910aa1f544298fe3109e222479b8405024a3f848478477006e0a9c68249f5806e415219bc511066e101415488c114661e7c427885510b205d42aa8f370faa3d2c5cb898105e60be455e8001002e0aa442a87d510a63f8c42788891e6e136420281250972423c7f08477054e0ea401a89f4854f14440de8abb01b2054c15381db0ba6128431d49f5a07a189c4fa43a9a06e189c6a043378a2204948758005080a0aa44608a33109e214c42a885909ae13642aa8f371fc61f547a58fe1088e075c23b844b23aa28f4000801713020bcc17c82f518c234a401a8def037a2aec06c8aa5173a0a9c6668337075143ae0928405055228cc42785551e6e423e1e68447001e112c00891d49ecf08147b38200a1130a548a64b0d87660e840fc88dd070e2c32840c48b1fc141e63348674a0ef11dc13e83baa0af0be443d5031852a25dc111832106120e4c56e502384fa3da2610c631052a30843b48675095240768bc904090e70be44395017979a23b41424aab84ea45da46ec63100720a4c8a38aab11b9403e1168f64857b1de433d84af057921ce55b822d101e3d947a58872a00f185c14d848f04be19dc22282c319293f76444863e9f331a3c1e68fe699270f341054c8580563f7240dc2fd037a206a610c76906f926fe01c89be974f05ec0bb8b9d8fb220a4168815317170b540ac814297031f640ab4aff9716294466a48ad89c222b2526cff10c0206e24bac025040523761d08293175a45422e2c879109a1712456c01d11b922160de890e9103020c0de82f916f11f961e68caa8c93004485545ed9f822c3a158c4050561169e42a88591e960f5e3d08c84851b101432b8fc110962bfa0bcc839088d030628782fb01822a1a092c12500d605e48b0914b051a006c2d38713000e319c20288c10f3e0f5c7ee912b0c5e43ac3229100843f464c8a48243211209bc10f428d8b4e101409291611182005c00d817900d6001c633855307ae3f74895828d052a02ec67743d7824a00740bc85a700d62e743248b80824b04941d185ed0a2205e42d38abf201e0bf450e84e1203a1a2c15488551e963e1c46683d68f573d2c3d08708874714441d18433086a44f21d1c825085e419a0e3c0c110b1049628881790b4e1c4c0958b411ec218543f984dd09b21f547c38fc103ae130c7d98a0f0b8e125c203856f110a22043f281250f562a941d180cd038d0f5e4ba8cd482f322b4510806b02ea17b40bc8a4d174e006c1eb8a330ad240c474f4ba78b4e138452d8c931e19293651088ad0bda05e4006806b0b4e13840ba8009000e2afc00b862f0c461a2c75882b71ad505e603584e102ea001c0bc8a4d07ae45845198811104e15a474f87091d9129360bc851100d6001c52d8e9f1d923c3420282ed04060be411482b282f301ac0bc801b22c22e9a0bcc511151601fc371907682eb144417e817507ae45845198a0f104e215466a87d502f2055a456c00d00d6169c61091ed003a05d428888ad144213845268c9380d619260068648949b29347864c21944217b400e81750a2222b4270806b18422b1c7648a8b0106324a563c01d0dc505d628882fd21ea05d40bd8177158e33520bac51102ea130a610c6e31db52f2679682a8943b101450e4ba798ce41da58fc2a91f82195a37fc6c50d7a0b5437b82cf0d7f2c7c36b46498c5e40022f6c5a700d6003488445a78c9217b42d386bf0a2201ac0068007174e005c8b08811104e233c3849079080a0aa43cf88c110aa420426c87d5033e423c17e86d719aa055416786ff069e056e80b815a974f19242f68511080a0aa491f85591466213c2aa84351e6e2f2481145a78c9217b4556907900d600342d384e12102067c8944aad8a2228a617c8875880a08b415945a7803a144432485ed10ea28a455685a7084e408a384c2f9174d19262f6870900123e64321916118ce192441382950c5e30844bb4f99a2961c22794c2d50596401a610c2f11e512fd629f86f0975b0c0c14e822694db159c5fa421f843e0f22384c5ed0e122eb482b47099f321c242f6806b001a001c1058a6d18422e7432483191fba116c895c11d1b0d1c262f687092256415e82b91298c5e00248948977052a098c1118347161944ae38485ed1759415e28890570c920bf432186d98c2a3f147a68f8d11921b62384c5ed00d6003431686230d1229b47cc870918412eb65d686ba94db29b435d50b98806283a5d6c64705f21444060885910f23ecc5d684c308ee43c48074a6d85f214442f680c110b221e47d98a6d098611dc87890b89f3304748944bf59f322fd25d6c51309861c7c38d8bad05a517b689585eca197101486586568bdb17b403591372262006c8b08c671d16326c8a251619f823e3450783d70389)))) (q (q (ReplayFast.packedGroup 6 0x9544b75255a4aa3202930c01317b922e645c8820a4bf077c0f08194a27307840f184f722711e4616987911041497623f889f1e7210e21f6c3ed09a5338e23f86f31e82191c671525b89ee24ba92ccf57002a2fba92bd0050be5487e2068bd4a40b04cc2f94b3780263eea4b3c0f907620efc1dc83c3180e31c465281e50c22181c665827b08ea116c134896695c31834303850703c2078c09f802f243d17ce2ff85f2952f07940f18027240a01c2539c60d0c222b824e7c4551ea527062ff81df03c2181c00683cf0b2206524dac1df03c626d44e089a5029e273a4dac9b5166e052c53949b5829a052454b495f98562f843de8c02808b144428c8cd6808307940f1804112be00fc4da404183ca078c02280411269495623f8c1ea4a71be483f5205877e07941e181e30452095490282b2a4a32924924c8cd1ec148260ef81e10e9f04740ca451f83ca078428f412f83ca077c3a7812e981711fc1fe4ae98bfe077c0f08607032a064c1a5859092d70efc1e18c0a8c0b0efc1dc83c30762301c3de8c2e846b0ee41e18604815b112c308860707a225ac0568265046a2ba4924811f024a2f8c092920919112ba692481e503be450c0928ae9023e30ba574c01d024a047c5748be3080e29c2924c125249108d60928009000e08d4924c11f18e141b600e81e503c62ebc3c584031eba41b403c40ad87a21844303896b249249441e683b9078609ec056913b001d49261e886110c0e25ac1dc83c3249209ea926c66d0e694926928924907a21844303896b089602b405f898d017e09945ec801d2499263600b898ca4a30f44927c6110c0e11aa924c1df03c206541e886110c0e25ac1329249015a040c9258bd917aa2f5c00e8083249b3ccc16a8940a497112c9258fe0a24f307c6228c89224e325a925c4770cfd256e347895aa4930f44308860712d649161dc83c304f548f611b823318bd482e0b381212416481c3de8be2a46b00bc1768940a44f0f347985225804a0f4430681e503c218440f18b890341485e4259186a42318340f0860703c6250409f82ed0a0d48362aa8335018d08d60f281e30469480e27e85030c2547fe0178161028547e619791f3857e09528f8c3590e1d2c162a48b04a26b1034320913507fd421e2029086a3df155417051e98e1e447c2a484d0a3cf0884113803704ad13c63ab91e309e21d627e1c5450a9613424f6c54313d9046e162811a8d8b07d40fb86c491073f0c3bb483d8846167c2b7c83d110615ba8ecc0370609474601191bc830f061c00751cd86da029c8e686030371473605385f08b87170c3ad51c984de09241004ad7868e098a3f3cb1115ad05fe3f3817e89e313c48a351c78df2103c83f49a19306184c30789a0a37f08cc20690ce92f70c7c4bd4b5391923c9c796850f05f62d4c63a51bd827a050c2de81b895c7143c57151bb8b62176c30950cd810643324d7c299135d46ae8d585690ad63ba28d5cef10ada3b828bcc62f22f1406680c8e451c7a159c71d5019a03215b42b58e98a2f345e433a5049806641228cecec51d6e116c6d350a7a14e3b4c725856d1d85429e853856b0ace3922853d0a71ca543ae45990eaa33316cc2cb51978c5a19da8b8d17102dd464e12c916aa30717642ed837ca02706f42889012a2e316542d98444a2d7410433c51698c02149a7a2c0ed1e8a03c2189c34f062520362e181b886270c4c406516384ea07fa8a6c68d0012134400286251fad451e34684d2a28b0b3c4108f2d028d44de34586c50d7a1534195870e81bf02cc25580df220544c600e86e0a2570dfc1928380a2531a3427a84d0a203187422384d309aa16e4875c53f12b942662068f90a11f16c429f85d70c253f5e7eb902ea0b72c14361503d8ace191c3904feda466416c7f047c991463fb43e45037a2de118c22c8fe09faf0fdc8b784d29edb40bc1f9853f232d2bce202913e93f727ec5794ccd88ca0fca2e2c4e10b892a465488b28930f0bb44c34c618b8211d2512c48f14492eb60d589f290ff00bc7c1421f806e087a10cc08504311e0600d887e81fb1e0407e4ba78d2646725cec3cd20090ade01b82b68bab1a4c2ea4473877a11ca2aec55d11bd117608f845c971718c45d64b03805e2c0a55ec3cf213125de317897686b700bc1ad41fb8c4a07ea1f3c03507cd0f1e34683c6870b31e41c24abb8042041c01a8074930319147b647e5869620623efc6431c89158619482ee8a532ca43458a9089bb15540cd44d982aa2e2c167429d89ae42d20ebc3cd001d05d6092851103b60b2c3f28405055223043cf8a33109e214c42a885909ba13640ba85610ad222247f187d51e962e5c3ef89810002004400b82f105e6075c14e80370072342a14ec4d7024a003c30f861b044a089c15b8229047e342c5f08d570c820a7437b8528948b11fc5224aa58072003c41fc61f16191f9616581db0a221f9400d840505521e7c519916110aa15a441387d513020be46d390251d8d1f9616581db14b61b8c202879f0ab23b1c03f83378c4e3f5a165c1db0a22049420282a911821e7c519884f10a6215442c84dd09b205d42b0856911123f8c3ea8f4b172e260417882f305961f7c000801d002e075c19b8df28fbf1444519898105e215a446084d70ab248e40bb817b02a60b440ac82d5066e20cc6bc433780720ecc46e861f20aa) (q (ReplayFast.packedGroup 6 0x1ef45eb860520da30fa3edc12f0f22305422880970fb6052c2cd47a3817e02043d18c4c812f025c4a547db83c2078c4cc81e503c626ec0498938816f06f40be920d11f1028609780b700fe1f6c4af845101423e8c26b921c814302dc03f812f0f221f6c4af8451009a1d9c413802f247a0b54329404d8f161eec0f081e304ca02847d184d702820b545d78f33080625c43de804b009a30640fa89b892e348740f181e10282079401781f5027e01e408f812517c5257e09780b70fb61e440448c2b037a025c4a589cd185607940f1895f14e2008c201923d01371e1c03c409783ca077c0f0809713e2024c4a9409783ca077c0f0809b012e24f23edc7910fb630ac0de897116b2252c65e826918d525c63c8808904ca49144e686048fb71e4404483b9078611443ed826504f6181691a9225023e04943028be28fb711443458767100a2e5c426886500fe07840f18b591f462ebc26b814105aa25c463987db18e2047c4c04971880601fc0f281df03c63ccc0f88269045230c403c81bd17ce269c0258952816f02dc0b3812f03ca07843c8897110a2300c5f98c33112627747dd8865109a15a44138c05079e1a4c66a8c110c5a188c03589d092e304bc3c880b702ce0efc1dc83c307624a2c6018bf317f630cc4ee8fbb0aaa15a44138c051eae0b8460640b7825e07940f08335018e02fc3c58f5d0f220b5c4db8bf3183e02dc428826524d225c24dbc0c7017e1e2c7ae8003109a21942ff860702ce164c34981e503c2280c4f2851f016e09949348a19130226da50ccbe718e62b646474a0383ca078442889e59806098c13e8cce93a3260460449cd88b632f24e0c5671e9126f62ff8607222d25c660c8ad917a925ae2899066929707940ef81e114ae279404a894a92cf101c7c848f9837a49043c9414d88ee2092097c1df03c2304c90d812f182605343d180bf11f2259c93d896b19023154008801b24fe300a4b5d26d017e2e845f08b17104e0b4c16882f105aa2504002897692cf23e4609812f029a1e8c05f855512ce3cec570923512d6006c00e8bf892d707840f180031f7621e441384c114060b424b3cc1311f22ba4097814d0f46059c79d926d017e07940ef9207003631546449143185e3eec41382d105aa25045d0802f12ce2f8a47cc11d18251e8e0ef81e1088e06540908125197505360978c13077e077c0f083b907860ec40a680bf0102065428f8121059b0494603414d982610844e0812f059a0534008801724fe2f4408e925f1e6215546718bf2829b304c1668421025e0534227899718261e8c09782f1181225ac17c8c8e829b10843d181e503be25c48a1899705e225ac5f988f9029a166a4b5c1e503c202dc93a927d01660964002896a91f3078c0f2893903be269c062829513790b3609782cd05e2006c4cb42cd83ca077c609812f003611444b884210f4607840f189971f76209c16882d511f205340a4895313e22a8c04982cd14ae09641138005205923e60f281df228607840f18999134e24e4049814f1376274412c82cd137a088411380c514e600dc47c89cc92e3315464d86471e92077c0f085550ace06540908c88825f304c1df81e503c20ec461d8ca1025e0c1463d82f918ee1e8c19a8c55002202cc5ff893f12e2023c50c493f83ca078404c8091127d1e8e2ff81df03c2181c06387a3032531de0ef81e1017e02040ca851f17fd04be14a812e988b191c8b6412f83ca077c8a18c25187632840428cb70c8e304c4e085ff03c21844249847f025e3294090925f0aaa10fc4328003002202cc855926117fd04be2ff86070972159c2c8812e9877111c2aa84451826162c5418ca4982717fc0f281df0772181c1d8834d018e15542cb844504c611dc13e8c13189232dc19f8fa5184a450c63b8c7a98270ec41dc834d0bfe181c0638597088a30ec6228f3b18253116131827d088a11dc0638555241e3cec5fb904317e530ee00d83b107720d342ff8607018e165c13180bf1876408c14a8c449877006c13e847703ca077c03d928f067e30ec8a18f6919354a3e62a920f052a307a946c26522ed4a2e014927f83ca078493f527d804249f4934528983ca077c0778005130544e608f9138a50f44242f9528580323cca941c55524bd48f630681e10c0e078c91e8140a50311dc525527f816649f60568982a4f704842c5925ea4f3100c497527583ca0784428523d8a0e047c4a0500b8c1a181c805493398922774612404783ca077c0f18951008e24ca3c8c791006a2c9a4dac34b0b1e031a452c02913051f06040864511491e463c8840d0f8125be27b88688f8349d43c881e503be450c1df83b10f820c144da47c1a4ea18342ff83bf03be07841d885090a42437418283bf078609540f281e112de1f0491e885105f231145fe801300fe22f293bc3bf07620c1293ac60d0c22107264bc2f9192d49ce28c8c58a4db0f3400683cf15d249b23c8c1df03ca450c5ed83bf07620c1417c829b04c603cc19a84770f22142428c838117d92c9e0f281df164d49c62888a86a4df0a6c05d526d8bfe181c1e683cf0b2507b611681eca4bb021492e506184564184107509b88ee426a409c813042149ae3cd820ca4d307940f080210165499e42a88cd14912a8606280c91541499600e81f0a0232504808813ea4c7112c5d7496f8c1a0efc30883c3083a) (ReplayFast.packedGroup 6 0x23e2ff8607009207840f2801f026e164c063833503be2f9c5f08be317ae19140de856914ce2564064886080c70be401f8c5f002a2f6a026c03f00220efc0f283c303c6093c03840438086012489c8c2f03ca14440f0801f026e30ac00881db1862191422580470f923052023c049227204745744043803e01240f081e5026e2c9c004804322722ba2021c99f0f220ee41d8834c807f07840f28851003f013401f801f009218342ff83bf03ca077c0f083b103c644e402183090a46018a021c049227218a41e5860d0bfe0efc0f281df03c20ec40f1804324ae18c4182808e8087004c0238042811f1484031c0630122052c4c9808f1269011e00881e303c2047409f84d7205a0b540249139077e0ec4178830522922f8c16788271f1a4a0c26040438022078c0f0902d023a04fc26b82d5246a012489c80130c1a17fc0ef925f0326155419a80430a42018c49f8091008e052c80589c2812307940f08a1b011e25ca031c1e503be07840f1814f1336023c49d40439f1e2f8a00fc049009a079c1e8860d0bfe0efc0f083b90c0e0f0c1d89139180e14842888043007a452400f8bfd060a1fd417c8a1b04d62a5c5a78b890eb5010e024860d0c222f4420e840d125e135c460403f809a024401f80490086018c89c8be30c1a17fc28885210159018e02491390c1a17fc29080ad008f078c0f2807902e24524008812f1281010e024913900c500fe0ef81e3008e00fc02189a480c70ec41df83b90786301c30685ff0a4214440314091809a03140488049077e0ee41e183b122721444603409180921834308809107c6107489c9149002207840f1813f02820024909812f83ea012431480110a22147c644409183ca077c0f0812f127a02444f8412f83ca077c04c808f12a5031609780c5015904be0268063018b01241df83b907860ec489c8a0480c70efc0f281df0762078c4ab89ab007e2f448a4830517fa0be453c404d8022012430685ff077e07940ef83b907860ec40f1812f003200545e89139009a301c29084030a22283c427885511121f54031895702ae26ac18880c5045208b4038803717f9031631f864109420ad429e85d280c701240f2812f003200545e883b1077e0ee41e19139180e00440268403141e21643d0851103be18342ff852100c6484c1279143009200441e58bf3037a2dbc5fb406383ca018c01b803517fa2fcc116908b018a258a097c011009218342ff83bf03c20ee41e183b103c62fec0098bd9227231c42908511009a100c50788551f0e02b40bb812f001204fc26b81c4825f004402683bf0786484c0978c79049d05de0f281e1013202444a3412f809244e463885110c1a17fc0f1852103c2184460c81bd187e04740eb813f18d6124c1f1847f173102b60f281df03c2255c04789f6809b07940f18079126e01ca024c2cd009a0124056860d0bfe1844303812f08e905c60f281e3000e0024039412f80522682024c0490c0a00440b881e503c22144632801517ba183430881e303420124302812f02e34504026404980921e8c62440978aaa1d3a024c0970aaa077c0f083b90c0e020c0bb8171184a012450087910eb232dc38a89fe8c0b0134308860708d6181423b90f1012d1e8e04b8555241118163038611009a11d43c58f5d03ca07840f188a504ca214463281ef04522b6c5ee807908063e4204bc04d012e493a2eac5091049025e04b920f1849025e1668097194a49ec62480bd0baa24cc19a80c70b120cfc65b45d5809a493c04b8ca503c60784008811f027e13e43028bff13060994656860517fe01346548097194a112c30685ff02e632dc8be85d50ed2149a302c6070c224244026408b8a2207940f0844120ce28fc045898a812f181c308804d2122025a28fc2f91ecd025e04b82cda49e013204bcbff012e031c19a84b90c1a17fc0ef81e30a4214444ed8ab102923e0204bc097025e00440268441077e07940f083c303c62144632801517ba01c43e59223049d04be0f281e110a2319400a913b17b9025e0f281e110a2013422083cd03ca077c04b8c252402250c81980ef251209f401c82651779025e65480bf1f76025c624858f196e02de3218614812f02fc001887918ca07840f189dd066a09841328f3305aa2e440a0404d809a025c0978445088e442c23b8555227a329204bc12f059a013409780970f2230942ff81e503be184462481bd016e254c28f80c704b229842498aa08a3f0134624812f0f2230940f281bd03be02dc4a98f3b17fe07844f8808f2472219465080810aaa11fc21c40b7809a328479d8bff08aa32a2050cbe90fd602da04bc04d1e762ffc04b804d025e1e4486c8c25037a3122026c12f077e077c1d8804d0022007400d80170142076c6018bf917a245245fe830505f21e446048bf3089e29d40de8bf7059b047430241db83ca078405940a1825e442c026801b003a3cec5fc804d003600441df83b907860ec479d82cd24210136097804d16fe111c22287910aaa02fc2c48477014230bc0ed8c1481430efc1dc83c3076202843278c5081f7144441240a193ba294403d404d8142013428f8bf724fe49a407d451f809a04bc1df81df03c20ee41e183b10c0a437428f82cc8c0b077c0f08604809b04bc0ef81e1009a0474302d0dd15d10136050812f0f22305462684510f4602243ed8265009a))) (q (q (ReplayFast.packedGroup 6 0x1a345db4963872e1dda4afc4ef113218645e3495d8a82025a0d0c387034125661b2809492af0f3c1e685db0b21254e1b0894b869202524a3c68d09f221a24a1c53307a6413a4a0c0851e8114d61b7918e862f14d418b4551866215422f4c5e903a124fe0308164808b12c4022493d8d22147426a493b8e22094412a82bf16b124e61af8389012924de2b38f3c8a3f0e3c28f4935801200140f883df05aa4792499c01d219524c6274809692432ca405d858f236d23e61f48095068e0932462c4a7083922d600280c7888a031c22348a588ca053a41ec7c718e91fd6004800509d2153c7e18619205d0fb627a83ec8fd701fc59847db802e006c67847cb9a5e04946954703880a34aa18bc69d062e1c0a3d1c7c707f91e467e28f2d0fe6109c1fe476588962e7a3b0c4a1205d1d3e1b081988e8b274c17745c78b8e125441e401f823e00c427b801e8e5309841c7805c8e2b01ac311466385f2184e1088b1d02ad091e78382df1d3509161228247012918463478cc88c1f1a3427a801e8c1b0ed419391bc8c0f159c7a04605855a3a8a2ffc13d027e0b5426b8cb48be711fc83a45d3880a0f6a2aec08508fe311200fc01f09a114c67dc820c8967129c25987788a5f24843114523905e15dc04b401f803e3f5a28fc01f1fed140600f89ae89c7007c7b644a1803e480a24cc01f21d5116600f8fec87f7007c4ae43ed803e45321e4c01f22010f0e00f91ba877f007c84743b9803e25ea1d8c01f206d0e7e00f90e68623007c8044309803e1d92166c01f0c1d0ad600f876084d7007c280424d803e476a11ac01f23ed079600f922083c7007c8cf41e1803e45ba0efc01f0ab9076e00f91508343007c8a7419f803e14c20c6c01f236505de00f849882e3007c8d6414f803e470a02ec01f00b9053600f8bc0822f007c27140ef803e1162063c01f2071025e00f8612812b007c1e44091a3a613843a2408b880a0ff43dc885300022b3a025c01714a901265a087f309ae004481740478036421a022c0ab2475010e28784488083045c2f89120803f01240f081e5003e04dc025401f8086011c045801f1f76209c40880410896010c02481e503be078493d8045066a031c0c98555000e01ac0c6809504c2099411a920b0e1245246444045808649ec045801f008a024462a8c888123144404b404580920104021927b0116007c7dd88270896024405f804519aa335a022c04324f6011404bc01f01162a2a048c043136a49ec00f808b1f7622d441381df03c2024404b8094818b100c81740918092332c66d8cd10c861cfc7ab82d10cc631c416a82650122231205fc3cb0c4a067a056c47f20d10256288808b003e419a020c0410116007c7dd88270096111423b801f01162094024804303c2078c288809505aa0286018902c812b022c00f82d119ba0cd48998c888127000c42c83fa812318a4024408f8c5224c2045c043017e4822026c82719a9012e02380438bfe181c021804d0b2e0ec41dc804a809b012489c804d009207840f28137011e304462c804319d218342ff8527003e181c2ca8cd7137a3f842b5808a811f007c28c808f104a11dc02480430bfe3f8489c9170811f010c1dc83b1017e012e1a680c68087013400f804903ca078402181370122012c939808f029a2dc2047c043009a012c939804903c2079409b8091003e2a2c627404b8f22012c047801f0a320bf438e408f809606f402481e103ca010c09b8091009a18342ff8527003e077c60880a12272011438e8957012a03e40498aa317da296411a9149192d012e02481e103ca010c09b8091009a007c61b85190006209423b8b71150e30ba021c01f0092010c01681db08961e44047804b18560e7c618404b811e013400f923910ca012c6628cdf08fe1914834404b803e023c041878f203648e442c85ff0c22124c026860d0a4e007c0f281df03c62cec28c81471f620bfc49d859b13b2100c92a804b17c200dc039408f809a31646268c53182a146432284488087012489c80910086135c0268045003e1e3c5f48f2d1f0e023c25f889f0f2230ba047c4bf1975010e026860d0bfe149c00f86110086031c097808f0c3a1cb43c8849318663eec408867b052a09f450b9126811f013430685ff0a4e010c097801f011e31646628a5b19ad023e026860d0bfe149c021812f018a011430b80ad0e661d743038611009211c431280ef1982024404788cf20e103be0268045003e03bc6278c530297191409540ef803e01240f281df01221ca4412840308ee11fc1f89231000a03bc90f40c5809a18342ff8527008604bc00f804907960efc0f281df07621e44311830918660114412878f018a271c796889f05f218bc640412f8d261332062c04d003e30dc60a90f5185d02b602483b90c0e28bc3ad404380860122048c7911865023e00f8fba80c70f2c297404d809244e4024804d0c4a18342ff85f30a4244aa026c04907964a1c020d139009100fe00383ec803f01041d883bf00c60c24318803f0022007c02481db079644e4026811d24ae48141f5921c80c70104026800912ed013601f801100920efc0f083b903c64042021c5ff0c0e44e42c94041803e00444c18043007e01240f081e5026e17fc1df83b90c0e078c89c80470b26031c12c8041011e01340049010808349dc01f83bf078600f412680630081) (ReplayFast.packedGroup 6 0x2fce8ea908316952fb60408f3c96732ce421c4ad988be025a253d0a3199a3e6c2538ad894f304840188a7897cf13d48a349e985da2d6453891f90d851a8e4f486a28ff306ac3fc4be389de025a5f0c68d17b52f7649784ad08e12f6e312801e97b3185c30e86c295a7006c569455f8abe173c2614bd780d618645eac40513ca2d2a5e8c48708892f06349801e807f189427a868d07de00fc8174bbd8bc6455a5dbd02f0c3221a2557c45f094128864c984448c0f191c30349ff80d6003a4f5c01520c125ce2dc80969293115484e44ab8c8e11fc30340e5895603922dec5bd0a0d1f2e27086da86cf143c4f0840120ea1a747ba42cb823e049469e421b87020dfc5828324842b29240ab87d911a1060e30e8619044a080c111821b040105fe27c8fab12e5054e2aa821881b3085400e80170f9600440bf83cf001e00e468287db01b206ac0c140d9803a085406c801705aa0f440a98d3505fa1c0c8a24153802e007410a87cb002203643ed817f079e003c01c836705960bbc194813f065634140a989ff0307345c00b801d0f9600040c18d37061234b450a8d30859713e44d5897282ff007410a801701b20b541e887db1a5e0b2c68b9161104e0b4419a88190aaa1c0c519415381b20c7c178801d042a005c16a87cb00221f6c0a98d2f079e003c01c817f0bff0d9c177417f842a007400b87cb00221f6c06c82d502a634bc1e7800f0072341400084f912e60b84284894913d6155468b813f037a06740bf815682a7005c00e87cb0fb6004416585111a2e0b3c0d588210bfe406c55740d9802e007410a87cb0022288468b80d9001e0f341e78d2d1a5e15a410a801d002e054c1c28d0482a7085400e801702a5036610a801d002e288468b87cb0fb6000401c8d05059606f46978bb71a6a18c434880d90a12134426a84ed0aaa2ef469b833f16f20bc437a8153078620bc6964bbd803a085400b87cb1442345c1658d2f01b2142401c8d05176e34d434884d50aaa0c2469681538de634c206cc215002e00745108d17059634bc01c8d05037a1f2c0088001030634dc1848d2d08fe227c42988551fc61fa43ea80d902a609f40ac813d033a43cc0be4183802e00741658d2f176e34d434881bd0f96000419f8bbd030615542b684d509a612646964bbd803a005c3f4889b0c8634c25dbc017003a0b2c69781bd0f96146417e8b3b225e406c23f88211a5a3354184833f1a6d288600e8215002e1f2c00887db035642d409e81591442331c01c85cb0aa2341419189ff1a6a146417e81550faa21547d8889f08ee292c69649ff8c621a444ff84c50de1288600e82150fb642d400b84d7144234ba3e5c3d1023e1f2a5c5c03917152e661ae865c93ff1a4426a851d13fd25f62eb85968e170e1c1c881928a3f10143d143b985d202521d9c2fd2289085600d8215002e0ecc8bb851f04e60fa41e88011083210145cc8cfd19fe1be414a862f070a45641318221044633b408a83b9001225f4582870a9733101400d8215002e0ecc8bb851f19fe09cc1f48229048202543178b988a3f005c00d829504e633f41f489d3080a1e7c28f869119f1274e31882410602088228fc631012a0c0c8e791888767005c00d82150022189c5ac82ed14e22c2c28f8b03045233ec202862f173233fc344830307060ecc67b8ced0c8a274a5ccc291028e213c444863f0cfa0ae433a4215842a0e924efc6f90a320bf44ef421584ea00441f4829105260e7c4f9861b00d606d40078095042a477a5c8c44f204d2e262028c7496e30bfc309476588fe02143b283f6969f18248104b31810a3f044318fbb002207724d8c07d01f226c43c74b278bb2129404b42b984de473c04a41db85720ef41d781da89b31f547a584d895d318a415b4ae18a922fd256cc26b07c6160c2234a858c5a2a12567c617088a3f8464a85b30ce60d443b8872f0b292ac629c80b49547135c93c41699f6205a466a4aa18d22134c26885710a36025a54bc009000a29e627b8fd10c32111c53c902e9527020c8094a8b8bce292a53cc3e30762133a53ac45b230d0396072891094e71be48158fc48e530c7c39482629333191c2b68f3c8a3f00bc5818203040a0afc04a421d9332083210dc21b043a147a538c02f130d0af63b482bc94cf0cb412a4a618f0623e658188f894b346a452bc50104bd26ce20689b315b529562068adb01f2279e4f38054947f436454980ba943706b42e54a1980620fcc81784a50941285e3b4862d19b1281680f805694072b948419186940301dc03884b5082927be4f7814293ff00e40d58949098a27de0ca91570331252601481ab216a25244d549f185f6494a4f2c50919d60f7a09ccfb50b1a0d2c09c81989373098412f8347068626e24edc3b7077a0bba4ecc645089e25924e9c44f12fd27461169264939b163c8d749c38c8635724c9c0051325269630c858b134a13524dec10b016526ee23f909c93730a1c04a45758aea2f1a4dbc4f71f6926d627c8fb4935f3f5409f49ab93d604fa4d3c647247d269630c858b1343126426947a5880a1e943c0499b8a8a04fa416c40f046e284c4164999819201524c9c1ab01bd262e23f8e0e93071624269497b8bb20024002853907e20fdc2538619092613442b880ee92e71a34850475788ee428a2f4c45502e50e661cc85e88a6b14d43ab49718c4a)) (q (ReplayFast.packedGroup 6 0x156630c8bc70ed21ad210dc47f0aaa08643238dd50b1a363c17c81bd225d022e5148dc9080a09141e8862b063a33ec012820700d6186428484d109aa135c2aa85b10ab200d46be85170a1a13b45e580010e82370423f808b0c8e375410d8381063e1c423a0cd7d1ba201ac4d283090afa363c0e78dd51202025c0de874107fa2dcc429827d0fd21214068474188ee111425684af09622a7c54d89510e8203f25e5c7b907be11fc4268dc124722f264d28d8e8e23186430b83050e220e4c37545598c3609141e8855894531014122879f1ba11566315802513fd0c761228dd1002e103c18e88111f82212c8608bd71b910c7617c8bcc848b156467d824509ae0a144238f2d09f20aa46e442458ab233ec5e482d5081e2f2c11b801d048a213c3d98f5d1112015c56d864102b2099437b81410d820dc418e90d9101909162ac8cfb00d618645a282a90a12420a113c225044e0a4412245598ab23724514908f8a12251a514c06b0c3628a45f9cba11b5528a65148bca8ab32f2c00e842b880a15642888a3308562fca5e4cbcb13ae135c8478dc913da2f243ff442b8896155421584471b81423e5e589ed0ffe3cb40358619210f13442848b449f6f3edc6e8508389a2372283ac40709cd23a628788e8a0db002c4bb506988fe0f12830c50f150d054e2848152a0b706f4828c51102ad410e15e8444a073186c01a8b6ea06f36ac4df8d7ca05712ec21c50238896135c222909b09a1408640288110f392eb601081d694df29bc7ce4b0f80522eb21edcfc110962c3c1ed501f8c8a113c30a884b07b5404e3c9800310be21344c04959805a11a41f8438987122562808c4b11861402e1938938985b01a419681190c123fc2055c0ab185940261b792469fff0ca402e4ff79c5e11fc7854feda32e0d427ebd0a3090e3d227eac5410a41337e1d78cde9fa3040c8f5848f133e0a6c892804584be01140794fcb848a3ffa7d5c6270d95264e4c990589f4b103c8cd4f8189ee13e4315443b81e203cc002843b030a02ca43ec25f22f60b0c5dd882f04f503461318fe1066a155486640cb8196184c0ab912f0faa033c5f440cb8196216420080d1019a21f2065c7a10006032c1084f758c4a28d4304912a9edb1be492486d48d671da41c091090d661bb27b4c2fb18c53d260358f9b18e6428c79dc8b30a8e33c6246809699d30be417e8e8899c7122c04b4cdf858a3d1266ecddf010e380266dc54507cd1afe37c851305fa1afc5c945a38e76168c39a45c386e2170a66cc6451d75335e17d8a7a8fa31f4466a4cd19d2a189c77c4ccf8a260bf40ab4ccb99963a324c4c083037a2622666c1d50c4e3bca665c6271dc9332600c8d76998b19147084cc193da2e344024209900e082238cc2fb0e312b5617c8ad4997b00240838c0d19770e2c0764cb7820e263a656c5670ff532a60a18141023a20e2652c0330c5204d41718165205d32861de83b504f61a0a4d5c9ab0289326e2b8809686f7116c1bd4b1985be27b23a6c40d0466223418d4719802a2c620b6c71902da1d3264bc2630c6a0792647c2e70b59322620285d31e4a0ffa4f6c237002a07c2359c6b313d917ce27085f2842f0f3410b4c818b6a1d6a63dc4ff20b504e62c68138857b18b415e4999810e26624ddc085137528560428a149363004c4d842b984e60ae249dc32f127524de32389369737191c5cd42b58b520ad221bc645086d148e2c1852298f30b8c8ff439f805e0e7a3fcc11d0ff1300e6018b2694f3162c53c4acb80522b2a4b8c4f512e12ba60138ae893071a4c4c147db803a1f6a38ac00d0e2931de00e83de850f0a1c8bc4c73805a3332638c02523910ade01282b6844718bc11141a186420682593c5b3164d269609089a498d70e148ac4c6585861a1a4d1c01d13452fc603e8bf0944f005c513439f87d20e7a2f0c6f10bc21bb225ac4b500da443a502c40d046628145a24ad585fa3afa1dfcbf5077d03d600480f48bc71bd43768a0917ea178c2a18096844700244bb829522ee088c56a81a104c503d614d80f49383190c22a80811381317e0de866298b3177c2f0867a98af177c2f0867298a712a433d499b8a7e266a628c9db0b95313e28c85111da131362a38142989311dc7a04c3f829a2eca61dc5831fc11bfe17e86fe986f062441c4c339c1a049470c4c318b66175c04b4c2f9bbe05d46ff4c2b97fa08b469c4a3985be09a47ab80191471067e2c0809682ef053c22f8463033e05dc7f04c258bae149c300859686071404131430186060c0404a49ab9356134260fc023215d30662db8fca91df0b7c4778f56982b1a4426a4c13880a17b64b285ed0c29092612481fe8123113c0484c1185da3dba3d1c40d0f452ffe2fd8bfe981b00d40838f448237011408d84b507e530261da82771371301e01986291f052b2e0d580b08ea31d442384935802e1ecc7ae8f3700ae056449a473784c21cdc2df8ac28c1f0f3c56543e18c4a183a09cc3cf02720d2c05d800f0336039c60240a38f763cdc05183e1033a48a2602c39522bd300e2fc860120a123ce2c3873a8ef71dec4794bff891647025fecd2b046639fa5fdc7c7028d250e3bd8c568937126c2d2894297f3101473f4bf785be1a8a189c77b06f2437c18942c9896e0b2482044e3822e160c23641e183c2175c016846909c52fd62fd86090a41) (ReplayFast.packedGroup 6 0x186c13f8d85004242ac63e8e3684ff268471d90071bba09fc202837b1c7d16ae4d08e3b1c7e09fc00b8fa11c7a16ac22d87a50cfe259428784770c86390c8218e448b5709fc00b89a11c76101471f86171b0a2dac40886150c8620bc72285a92082434c33b8263150a19d423b83510b5619fa869c27d052a434c71b4fa1934213ac71d49a19c7e09fc2028fa113f6345a275c4eb200e3772275ce3f1342162472286430ae215f413f840500d618648e18d85105e025c27584d10a122dd28e1c40506f526860358619134213527d0ce3f00d6186c13f8a151bba40cc7d04a9d88ee2a728ddc6451ec143d620990f4a36f46dc8d98e3ea36f009c1fb902f07963e6c231800f00c226ba8d9c027079638ec32286151f82227c7988ddc8a9318b43b4837f0a920c927f4c403028d25ce22392331fd11c3610784050e191166349847508e213d4274845917d512962528972a35f10140f8495d8bae25728d6cbbb0ce90a5e14b8eb68eff0be47dc449f8efe0b7c16d849e9f733ee41074ba9975218528d4cdeb08fe399a8cfc2d501453dce34884d309323052406c40d1ee6434a04cc09903010c9637583250de91e763d0879c86e30dc4406519b8c4a13ec7cd51979a7a08b46974aa18d222a842be84d28887110c671c48519c503be01880eea31f00b405c517d867e0b42077d17909ee03bc1f84cf1877a09ea243c48719e13d267a48784a2f300c427b811f07ee1864268516f800e01ac1f9516d818e0fca534ca6922c1257e2b8895e94d313a45345161888a111c2428c9a858f0b1c19c515f915e38728a8c62919091ea631487a8976f00c427b8bb6898f131c8785035a29a13dc08f85b30bb240d2498c5b9126104be0a6812e8e1f187435e870f076a0cac8ee46bd8c3a2f648a886bc899f16cc2dc84cea15f009c8574911896224423acc4e919350dae19d875906d62c228acc73f1c4945461b58758a29f153c4d7514d89ee450a8a4c4f50d1a13328a1c11f099d10562568414a2830a541104217a39e085a5f1c53f17c544ee1d7827aa273185c30e801e877f2824232802d21460efc2235135805a075a896c02b03ad0f2609083c89f7b18a455a49718c4a1a347de85bf0b6a25c25e1c46d1785449e3128ab4a24313dc22e8959012d445e6428470a20300a40eb50f58822025a1dfc0ef077e0fc2878c00700d640ba875c06b20a9439e9238262876325c41d8803e894f189401684a6a1bf08a45384ad988c62b62865c6930ae62f1a080c10107dd16768ab82628adf16742b750a1905233525d2c44b174942765a08b571079426e201925aa12318a45e04c2b86e6178a55ac691003d2ace65482048793162c1e4471795661c5c55a4bfd985608dc5fe50838036005c676503989ae136262ec01d18b940de2ed8bfe953b434c54e8bcaa017067404f4c9b8afa326a7dbc5db238136668e089630eee19dc1d78c949ae341cc1ee437b80360dea67accf50032004c6954cf59b32005467a4bf3803a005c6974bcb846618fa5e4c62d06e908fe11f824101292e56193832d0281278e5078b57038922ce287889e8e53278c39442979d82159c75c42899166151c04b405d85120a5c02e893904c12dce0418d74960f021c0428d708bcb185c33a86770bca1dda086c09503ca0432124c02504de0922086c035021a3d1254fc56d0f292a6e17f851914ef499c5a549ed8c8e1eba4b6c9ed0bfb17f45a2431d80d618647e0884b063a0ffa46cc23722691d2e43e86748e230a2c805464985f210144098b4b04fa21545ca82628b8b27144b68a48885702147dd431d8a1233ac63b4245804640e20f8c47f010a3e420e1c2f909b1022e0458cfb038636ac0f8831d160d07c60458cfb03e2070c6d5824505be2c82153c61711b1070e0e181f1811633ec00a8710838709140f881c3054e0b7c58a42a780d6186c15341c380d6186c0e182a79b3e2a6c7b541c383e20a9c0e141f1840e070c19a824500d6186430b9037137e098c130842b010609940f38d8f14ee491c8ba82f105fa0dcc60286f51ba5022e035861b17e6091457b808b160d070e1228a9f1042207c7938f5d03e21c4416f85c51b56070c0f645c58c3607c412287110002496467d806b0c91156630d806b215507c654f881f1eba0914035861b0ab22c1c6db82df03e208dc1168cfb0f4e36aa2acca9f104e3eec2e28dc90e96370404585588e9726946c78083011640da2e2c829104e091427085c50e96370254fc2450c2e3d5c1698b071b3e0bc40458dab1536089412180d9085640da54dcb07011636ac01c8711085635f2122cfb7048a3742388cb0701161c446d5442b960e2a6c2158dc895372a6c04280831792370254dcb071b3e022c6d589e119f601ac30c800310b2289c26b8a2989a214245a549e180d6186c480c02521551c46035861b002242ac06c4559810a40da045c2451ba20f44035861b0c560c7467d80250116374c37c87111b82156423f85190e830bfc4f047118116374c5148dc9080a09141e8862b063a33ec012806b244e26946be8d8f0437051c17f912d1675022e5148dc9080a09141e8862b063a33ec012806b01160ffc42a87d50436370491389a51afa363c0de82f902ad086e12283d10c560c7467d802500d6186c10d85599e6235f210dc2450116269c6ea8a291b921564514821b1b91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31409786310caa3d843d786151e96201c7e082251cca0b7c58c8d1d004e00dc46180010a22283c201855900910896062812f017e1952097c6551c7603140238e670ebe399437c87af112e201c4448e63134204bc1788d1d006e205c30b822504522fdc36686591f15205e0138e670dae011a401c0270dad1d8e287803121391d7e0238e670caa189428786151f822d1468e802721391b5e287909c8cab195472a46d19426225a32acc01008d032e3d7889720f6201c44484d715f24992037c2ed16b2094c03783b2818b1b4486980cb0caa18a44e280c48da339240658c070cab38ec724865515ee399232ace491c7608b4065804704a6100c2e2c51105f20aca2d3c2df0a27144417c8cb4818b032c72480471cce0b6c06242f5880631d2062ce3b01960bd401380471cce392411685131e5622bc4088e651f1a18947cf84d7018a433a16dc0330c52169c16d449f846621221e3c50f081a46045a243b38066141465488de85b700cc314906f154631d2097c50f11b1032e72480cb025e011c72a82f9080a0b6c18bc79f1cc90b6e5388229041e0acc3f188090a1231044448e6904db1d8c320412f9caa38ec55680468197395472480471cce0bec28780cb0b8a3992065ce67008e392472a812f0196143c01282fb024a12e4313906f09ae0bb4538814300be3dac18585251235032e71d8e55003a399c72482fb008e04bc09284b90a1e008c18585250196246c6f1412f9caa04bc732804700963472097c26d008e04bc72a8d1d002e1a2450e862707650abe16f8b2084db395471d8e491a3a08ac09786c9002e103c17c8803202e2f3480787e320fe27ac16d8811062e212c46983dd102e1954136412f9caa34740238e67055e39240978d1c8767135c4f4412f825e38ec023840721be2b8a157ce650a1e41d20c1c45b21c104be00b822b05f644347b240479cc204bc3488047023e251c43484ed182a0abc30b8182855f3984307812e83070c942ed85491f9104be1578e61093e00941d9862903060abc1d98629093e009473380471cc2392417d85191ece21d4732868d09ea07ec1e386ff08261044097833a8767127c73382af1caa1b4472484050766277c16a891f1cc91b467338e55008e39844a38a9b1cc9127e73382af008e398424f80330ac7146417e811f09ee2edc26c840310aa051a24fcd1d1cce011c7308e55080e277c61e42f59a3a399c8df8e48855f158c0238e61055e1a4426884d705ea38ec1e7894709ee399472a82df003a1b442028e4918ee18c401b884b054e188a17ac5631cc20abc348804709a2135c68e8e3b008e39844a384f71cca395416f89d6855f38ec73382af1cca0bf428c899c809f005416f82fd0a322e4c1d988031042013c3af42af9cc2011c4a34285880e31da023ce610a12011c15782f5093e18c428d82851a3a0094121803715d2280472a815922e62d2a142ce61093e011c318869105ea0abc28483cf168a213c42a8f370ac6188c01784d90c52135c1428e54893f0bd415780470a123984733849f1cca1b5c72a8629006629244678fc1168a34740c1c243006e060c00f46d7893e399473382af0a1229da24fce6705ea0abc0238e610d1a189c24f8e55006613d4585892f23e2100c36182d52289127e17a8627008e127c31782b6893f0bd43138e610d1a399c15785091a3a2b9442788551e6e3d2c46686d70dee2bb414242f5808e14247308e3b1742127c17a496d91b22b9c4b6449f8a1238ec3d58d1d008e39841e7849e855f011c17882af15f6090c01b82250c622bba57dc2af05e2011c2848e61079e34745a2840d109e3cb479b88891f8a0bf473386910c62188c3148e631caa28348c38e690c9a2bec31d42af808e14247308e3b055e2e8673282df12da347429ec3cf023e2e82157c2af05eb39545f08e60855f38ec1578aee85e732bc9169264855f101400e80470a1239841e78c4b0d922d2c17a82f3109e1ecc7ae8889055e347424fc56317410abe11b88d912da015c56d863f0a7a0abc24f4aef85fa399a3d5c82d1cc50e962db8596808f14247308e492386011c72a83a51c7618a43d58e65200e21d67308a49119e3f0427b8aee8f57011c72a85091c92470c1d28e3b0c524724730868d09ea077c18788550f5621621d2c22d1ef60acc40784031e96094c5af8e64808f470c7248509080a2d2c43a881310aa38ec13e91c90ac6136426b8047074a362a8e4c0250066347472a840f04660aca8e1c2f91c91378e7988de2a3671f1c57250d3988239a2803cab51ccd3eae1e78faa9f43008c68e4c418c86398a590c015164130f64a38e64924748fc275c6451c7d139e34b84eb0c8e1914722868f0c5a1da461e840509c2171c88484e70a1215241bf83250a9a248a61ece39140e27161e5910889d710847b08fc51f0e3cb42888b451a2e008c82989c5097e391471c84d709d6100c878902f2366281a4d0c50f24a113ae61e8c410e2613ac71c83cb1f8a3cb41fe883d07fe11dc72185091eea44222e3c27f0fc239022d5c42104fe390472286470b5638f480c90ac8b57191c28f861510963f14796806b0c32322421386470c2a212c7e28f2d00d6186c30c851f19121fcc23f8451002e37746c290331a2d13ae30a884b1ec23e1c2708b410982174c28f850b0b8d09fe4d08e3b09d638f42d58d1700d6) (q (ReplayFast.packedGroup 6 0x1a4426884d30a3605343b484b30d22134428d851d09a600c44d585c30e6a448460c4af9807e449c0974acd95ee39b2539c5db0649275e7e28f2d09ee431c43485090a3a0ffc2cb8403220a48c2443cb451a2d1eae7a3843e8e7b005409546879f762dda2d5c5670c9d04be09780470e7a1a1c09785ab0972011c80c8e3f0f1200044ec47798c8e18547c688e0895702142554687825e011c343873d9c72275c72f4687808e1a1c358ce3d152a39aa343c12f007e0a3c2d5c0470893234c556428f8d220f3c02385ab1fcd04be01f8047025e0a3c2248e590b8f1914556453785f21f8a297c0190f55112601f812f051e011c00e8a95080a07c46f387690536097c29b8a84886f3f1488a8896863b15544ad428f8d1e011c71c8e3f0c8a113c18e8001002e006c68b8d850b8e101450a90271bba11dc7a1828f057a1de4343852e863b276471f412f808e04bc72b84491c7904be01f8047079e04bc55e806b063a18ac72c8645086e1fcc00c801505c2251c6c48d1b0aaa142481982191bc110de3b480850102378421b8d888b9309f4542431d825e0c7455e4437853616a433d8a85091241020fdc6b106fd031603588970c2a3cdc4318886807f011c0fd803f1c9603147298add1ca103160fd8e51007e392c0628047145e393c2878e4d0c8a3e9c92841338b92250a01fc1fb1ca238dc06280470266394c4f68829007e2e4c727403f9ca2189401f41339ca238dc1e586931c9a19140998d19004e28bc72786f923763d2c38a8f3117ee3d5c6ef873d066a2b343794133879608dc2068a730266393a01fc0471ca6191c30a8fc11fd200fa0fdc047086e07ec73e8e4313af191c55648e18a22414a3cec2530db7100c51944e585f6143c5a9822d1f7221c42728fc48d97100c129463b926e2d9c36d43ef900e1e720fdc63b086e275c023403f89ea00fc0fd83ef0bae466231dc437008e391456e863a8cb30bec11987e28c7710dc72280470c8e03141e58e3d05f6196472086f924a23f147b68509111a1d748bc8bb7206a100c470863a8cb338f41e586250d9510de06284370cb228bc57b8e788cb310dc0628047145e08b466b86591ce529de73986f31bd1267632286d68e330b7c38c487590e2139221bce4310ea011a062c4371cba391c0628e5f008e191c0248e38886f03140238a77133a390c73e8e750c8e18544318f611f0e225c79b8567089e10dc86183f920a526760628a77008e267456e8e5295c710145714aef8a1e414a576ce4515bb191c2878cac94ef03140238a7715ba39f2574c405003a1e444b24add9c8639d42278e6f079e191c44b86151e6e218c8c380ad1a4a37ac825903315ba364c346826902e639e256ec3cf0da240cc6c94aad9f8a3c9c55b4a77933a392c1e780c51ca6011c3238e4d089e18544258863230e02b468c8ddf0c6e182a531c3cf20661b446c34743880a1d0a443ce3f135a221a4cec0c5133927ae4f687a11e552676023899d13af234c02449ad889e02b2024c22d0091267602389819c8a248e323891f9f8a3cb42028146923341546c748d38c8e191473b48879c7e113c8c38d171bba0f3c4438f31002236140408980910f38fc6ee844f2066461c68b46d188a22fb47a88598889339ac11686450da10bce2288fea818b0c2c02380c51c86397400e814b93b239d2062c047018a052c72342a993b239320a5ce37003a0aa4725814b1c990aa671b801d079e1a4c7268645089e225c30a8f3710c6461c0568d190e2a377c4c09033205104a671c850f1245031615480470892031472c850f0c8a0bec85f8fc51ec21f8c0f58f2d1f0e04a43f940c5803a0bcc287888701890bce00e868b0746143c7e28f6111923e1c17948c3885e3e12443c4e105be26b2224c0471c7204942878e3f0c8a113c7e28f61140611244648f871a2e37740118f310c420bce17d8b47110d0aa602382a91c7208b472c864500910aa615488c30c562af417948c3808e0aa400e88c320020c744ec8e6a863b0074202831d0cad0bce736822d080a0b7c17948c3808e0f3c7358645089e0bec44b89190fc6185479b846f045208ac43190c31a3e02b42018abb1bc921d671f88498c8a205e17d8fc51e4e084413e90f31ef11eae82a8d888ebf19143f1465985f6191418bc22d0fc50aa671e812f957a09fc31540c59ce6191430a8f79066a267c2158de880930bec3f14047818a18bc02480c5055204bc3af8317008e144402482f1024a101450788c110aa135c01784d8862f012406282a90cb20c5c3afce55079618a48f64317808e101418b8049018a196483691d68cb30aa4097c049018a399c0978e5515d228bc68e8e65081a277a097c047024a399c02480c50562135c2708e650c4e1a2c0178b2c80931d7c02490d31c761964732812f05e203145af881f1eba2c6468e8769052a00dc56e412f8cb204bc1e580c505521d7c31891ed070223ac14a8543223a08823afc6591cca399c71d86bf008d196602490d3018a04bc32ac62f145d0aa68698048825f38ec72a801d008e049409782f10a22287415484d710aa1eac7d084d8825f38ec72a80c5008e04bc01b8d1d14c6398a097c9770189012602380c50caa0124097863115d234742acc40d16b90ece1d98b08825f04bc7334225881a20f2097c04700921954019850f0c524272024c0471c76) (ReplayFast.packedGroup 6 0x7417d84050e1a0acc284869a809f011c01c810f1c8a390c30e86171246013a087c0390c3a185c023810f029605b4032c62f00c907ee68c87991bbd05b600e862f0551052e01c862d008e00e4087814b045a187430b816d003e39720b6c61705f61f8c3228bc11cb1052e01c8047021e052c00e822d062e083c3a188108297007417d814a821f043c89c8e38821f18b472184eb123d01b6202861d0c2a44c47e084d7181613442848b450c5e34645318dde80cb007c723404f803e38e2021c7c714a500fe00e8452807300fc02183cb009e14dc1d285570072088c05f87a7008e0194042816d0c8e0b5a032cded0c8e07ea01cc03917160e841498cdf1e8a128c032806d020e043c552916f18b643c22abc3a5009e00fc0239019070a37743798e3e874b14dc0278043007e088c1d2822307961e9a16bcd271cf60b5c92c4537807e14dc01b90308a6f00fc02784e7852a45ec131834d075a0ebc12bc38704ae08820fdcd030e7a3792027c03f009e010c46e84e7145e011c0fd8b2b006e05b4322889d074639aa0b6c0470aba0b7c0b6808508fe330436e8d1e83f7010c01f804f008e237434784e7145e2cac01b81fb0c8a22746908de7042710340f841fb808e15740b6847f010a1c020b6c7fd1a05013e2738043145e00fc02381fb161a05b401b8213009e0b7c0428cc11a4a1afc68f416d808e2c3451783cb11c214dc3228e6b1cea2c3416f8de708fe22cc7d68367109e21542ab82f711163d2c64c82d106a605b229bc047079628bc58688e105be246429b8e6e91c339e47368de90a1e166c00c8d910446415244ec0151a41013e6f5804f1a051a16598861483bb3f0443181dc842739e47368de91a46143c47041fb808e00fc02183d1157a26fc0fd86450d0a39d444e8de683f7011c01f804309ce2af44df8a2f042600dc2ae82df03f637ac69280851981246617e90be8abb42f42ae4213957a26fc3498a2f04260b7c54690be8427084c53b48e1802a166a273c043145e0f441e5803f008e23848f688dd00d6281c6ee864509ce1bcc71e85551f8a3054796830c91c3010c5178e41007e011c7218b0d1bba227623f8a2c905718942828253236222623d6c68f09ee21a4863851d0a3615cc0a690f512b11c061098f408bfb2eac30a455d8c2a2e346914537a3521b72153c2df217d03162fe8ada808700fc02380c5054e010c72f8511070a15746f042a7818a00fc02382a7003a010c1c28537010a27646f3453797d23e1c0ec88e11ced12a600188590f163cdc202913f0fe50d9689988fb06990a1e2b387aa8087010c01f868f11ba1da414a837d050e2a1425484930bbe17641c087330c220d9418042a7808600fc02388dd054d07e626186471139010e01f80c5008607e472e80471cb2191430a8fc111662c346f041f9803a00fc023814b003a07e2297c40512ca108c87e41f98a1e04ac32283850b36379a021c0c5007e011c71c8e4315da143c71f8645089e010c5018ddd1a2e07e41498349068a3f2a147c2650f79031601f80470a6e031472b8e3d003a10140f888dd1bc9031629b803f008e0f3c062828f1c72397c323882b0c2a14bc7dd842b010237846c4803917160a4c1d08c0d0e010a3e062803f0a6e011c147801d070a1eb2153ce3f142a3772062c03f0a6e011c06282a68a5f006400a8d8913ea346a153ce39079e20ac8f689bf1bc2021415382df1cb62bec34242a79c72330468d80370a5e3eec15340c5808e00fc062801d079e47b44df87ad93b2275a358c405003a30d47c88425175d03161e786911c7e191406291ec8a6f011c29b86b11cad14de01f80470a6e397473a8a15070a37aa29bca95007e011c4698537008e2a54469803f1302185442587ad023e24623d6c039080a1eb422790c2923300741e789d9003a2594228891896430bc47a64a95807e011c55e89bf0c5609fc54a8e591bc22bee8f786f2952b007454a89d7a35e379a3d6cde70ef7021461a470199be128a29bcfc51e5a146444f83851bc1136e23f8a5288a7005468d41fb9ec23d2c5c9412f8856185201fc047007e04bc0fd8e530c8e14dc3d6844908a6000409544539c9e394c2b3864718861b24726873f1ec21e5449b8607112a239424a845308fa40f41bc877b0e02136c35047ad8a6e04bc0fd803f1c9a392c34883cb008e18dc01890c7074a3cc42aa86f31bbd170e2d4809483f704bc71b803f008e07ec29b83cb1c9a19148028a2f00d6393c3d78807163234640138f311bbe11fc36e4537825e38dc723801d0552011a0fdc12f1c6e00fc34780471c960f3c0fd8e4d0c8a2af4517806b1c9e225c7ae8b191a32009c7988ddf0de6084e2aa90c683f704bc71b803f0d1e011c7238abd00d63934315844f080a084c4238f2d07fe14240fd84d088930f2c312820a825f14dc01f8047025e170c22484e68b8714dc097803f008e139c57d822d1f8a04ee7938f2d0ed2083c10682f104fa0e043d6867a825f04bc1e5803f0c4a04ea273c4e71c8114de09780470b8638f411689d71ce2191c29b49d7945e2b322e1c12f007e170c57c811f008e1a4446989d695f3047c1d2c691006213dc86384d1135614741d247fd8ffa2c622e1c03f025e2be42e14afb8c8a2bdc7394af98d2213dc86388690afe15cc28d90f524622c9c15e45c3825e00fc57c811f09ee))) (q (ReplayFast.packedGroup 6 0xacc3658f0c8d93371422489ac81a72374075813b0022059c10386c90a1e2a5425f84d70a4a0c2c10d80d321f5265655b8b1d167520ee0de851105f2198c0ab827d2036098c4108e2081a7100c069441f87964424224912b169e3dd209dca45003a107c773862d10761554116813b10e20cf241dc62d003a00646d985a90c6a00546a38611066a0d2415a80950a1208b409d882110e23d5c25f8ee509ae323a20fc01d003236cc2d48635002a351c28782fb152a3e7c26184d70aaa107c77289951075107e647894b083d2b1e31684490ed218d42d48a8d06920ad45fa90412382315c2494ac5991e2176280885d01292a5643c882910e23c9c79581eb19392a363b4868f0c2229ee640873494a719145294a5d95ee355a4d6caf71b85237607586e321aa0a4c0018e1914ba388a0eec1dd0c2922de32289ac8e0309c404a44eb8c8a1852229c2070456465a1dfc7010f150eee0438083165d03ae17a83bb08a60eec0758c7d116e3a3c5468e3d1bea0efc46e84eb1d4d22de0758c7d07762a3471e8df5080a22dc222844708ee15541fe88531fc61fa48668a51032122de63e80eb07762a3471e8df5010620bc2d49041037a0be446e8ea7057a41dc5424431802642621ddc4310775121e01a8fd0877703ac63e84871d1e248471e8d9d00fe37d453b8d2f0776111445b848509162a0404b4a77802603e42068233053f0a7c3c543bb81d631f44908e3d1bea0eec15e8a76877703ac63e8d9d124238f46fa807f08ee06f417c88dd07763a9c13e887d150929de46e8ea6890f31f407589211c7a3674221c07f02a3006c67240eb888603ac17a815118fa0a3472b844314ee121c8cd8acc94ef110c218c4311fa103ae2c78b7f165203ac490444385ea31f40a88a95151a0a3472b8443145e08b47368cd714f629dc7374a959242054463e82f51b1a22746f24197880e005c7c840eb869602ec86c80eb015e065a546cb7f08ce163c59486350696472c05d49cd96fe273405790d894ef0bc41fd4a638a220be45438c630fb21e847e08ac494a742fc0f587e286cf0bec1b34a03900e2c02495c2f90a2224aa490c0bb21b2402449049f5881a2f2a218c0351e7d05ae0af89ae81a710c4817409d866a098c130827d04ca034c0b5809c87f70f34884838111d6150c291844708ce0fea4f5cdf1003635ca4ebce910036367a4c0ce9500363682491d0f71f211f7603f80831ae51ace30a863d9f1a3f0428787dc8b93004c6d043f9880e2daa0a8c15108a60fe2246c2ff0a323ee2243c487088a3f842c182cc890f123424382cd116d0fe617a86b302a200a4491801d07f2383c2518a2f05510fe6491800105f206f446e83f908ca428c22384770aaa0eec13e8263066a2de21fcc1bd05f2005400e8eef045a2adc57b881110121b943eb8889246e055c86486410c7a0fe433e85c90321248e149828d0cae383c7e090a308ee0ff4206852f1a1923867d784468d671b8c17c8511150e1e84414820f03d60b3a0a8c1510d373f441e685530c150c3e17d8b14850318b435941518d3623841408923002a2bdc0a88d7f1af616241d04151845a06f417c8ab715ee20444048fc10fae22241878b3b02a2372c864825308061902491c2931af6195c7e0830e850314441408ab6923f0064405430f861201ac18748dd85f6318c3eb8b3a88b33da47e08f8d0e850c3e2c4869322161164187469b8d3623746bb88e18032400a46ec69b113a06f417c8ab715ee20446dc87d702ae142428889471b69227600c8b110cad221e804924c90eb44246c047978b123cba3a1cf9f16ae31d222cc45f0b72162422c473d88ee410a386cfa319ce2092146c01d05191a6e17a869a8e03467c79946e78dce318a34dcac721a20074672455d85fe2cea2abc62d027514de001878f11520c6a297c465088e22dc2c190f5246220bc25044eb856a40341c040c7805a11940638c7289cb0b7c94244a38946110e30b8797005a110a251c6170f2e3e6c85181311e75114e41785a9091e040c4cf829b20823fb433c444388ca031a1d8c10d03ca21721d0c3b122910bd608f830885532bdc71242938106202a0b6c3eb09de110a094c0470072013c08782930c8e187c71e901902da04a4834850f1bba185441e8f8d0806103425e8d1709ae009c8788f30852739c43168e4509ca39f20fdc08100321eaa032c62d00c905b63168e42821f00e4023810f02da07ec1d08453024a0a4c00386170c5a18bc36b8e5083f7049471c862d0c5e390c71b850f16a60bec41088711ec63e7c19a84d700da43c442a82f482db011c01c804f1c7a05b41d2410f809e00e4023810f05520e940fd84538c8a18bc72641fb8c3e3f1430a8f2d1f1a18b43178e510a1e22cc5a284c303f6391c00e852e874b18bc72542a9808e00e4027810f05520e86556862d045a0b5c3228e7485af143c5a982fb10ea3ee2154c04f008e00e4087816d845a18b473782fb0fc61914735410f8c2e38f4316862f1c8638dc094850f16a60bec41088711ec63e7c19a84d700da46dc42a888680db18747c38b82809f00e4316804e80cb18bc728404f808e00e4087804f02da01b430e861700c901b6154811f00d90aa6323862f1ca50a4e3178e4682db013c08780390c3a185c023801f02da39f472e864715d105b6116816d13d6397a0b6c22d0c3a) (q (ReplayFast.packedGroup 6 0xdae2df836a81bf001406f421f93c2087a251c02d094501be0378a7084ff189c13f483b88c6257a40ac081160d1f6e3ed8cf4893b047424e42c5858a30b23cec06b21dd02a60f380a88147006c051479b8c4e27a236ac11f1355056e18a815a8d5b0b7c35646398242018a2e7d1ef0f55155e17e8afc89d71e2470241af824206bc87f43798bf6261216ec45112c90b6669780131b3908be17d90bf1e9a49447b687e305ba0b641bc85cf045e250a23cc6451d450c36054830d1d1e13ac00b801b000210142ab80bd08f211dc7518645172113ae054830d1d1e03ac275899f0aaf37d428aca151d4513ae1a5810f010e12a2186c0a9061a0c4e75388491d450c36054831300220f2c06980eb1d4619147e28f2d0aae08cc6978f311bea0c3420f4313815231bc38984eb1d4e0bec3cd8df508fe021417d8be9061e3e44215859b1e96233440885151ec63cac117863906261b523cdc0d3015203ac4cf8481069634bc0878bcd010e1e6a275c0d301523a8c3228fc50c2a155c21582331bea12046974433837a1e72069c43301d602a474c80eb015204947468c671f823e3450780d3038910ce21980a909d63a3c035800d22123a9c28c864889d702a4035800d22123a9c40a8ea504a6100c75184eb028d2056516875f08ee11fc0dd80f51be9202e1e7811f0c151e66173893e8273047409c477f81021fca3a9c5690dd33e245b38f3c8d9708b417c8511156e1b2c3f140a981521b964cf82f9156e0cd47b846cb8efe230c40846c98176043a336c75316ce1682325c34b021d10ce0758c671f1a20c4219456f810e1fca069c40301a510ce08e810e87470e8c095442d886610b433f4531804606ac55c44d9972e1eba240c3cb0f310efe03f8db2872b09a422d83be841b18d44a58c96815303ac054810f023a03ac054810f0b0e08343368019003a03ac054810f1af235dc1e589b71af608b432588bb1f8d08361ca80eb0152043c336820d0b0e00642b7847f136e02ec13e82f915ee24a43658dca841b0e5433680eb0152043c2c3801900221b9405d822d04fa08344d6880f05f2144428284d8872b1ba43368019003a03ac054810f09020d2c05d813904fa3b8423f86c9045a12742988eef072a142415a456f827236fa240c1391b6911ee23d84810a6615ba374c66d0032007407580a9021e161c6d986e5817611fc13e892a8cdb03ac0548a3f021d10d621a84331f5916360d5858d19c243745de8818898300a440c849d0cda15541ca84c11ffe135c4fe466da16a30e440c44dd837613722f9c47f010a205400181f10b3621941e9902a8b2719b439d4587869602ec40c849d0b0e251229cc68f0ed22b4454645378a1217ca15ec50f0be504ee3e388b2827304e467040a98152047c05480eb027614dc37482bd156d14de4358015010e01ac0068009000e11fc52282f9037a2adc4c588111f821b943eb8c0b01aa48dc20180f702b201cc8848d60857b20447c68830827704ec70c8593186504ee035800d1076442478182f91329034e26b90f0815303ac069813b015214e404382bd0a6d171e37c88d88a6f0054349800310b214dc27b90868a6f00543c7822b081a14dc2ab8e148a7300f41e782070a7238342e383bb005a3f622e3c015101514e600a8693041224cc42c84d7210d0af604386930527101c00a8003117a21342848ceb050902a609d80d30d2603ac10382930022007400c889f0b8e22bc27b90c709a202a428d814d054712cc1f88539057902a634990c70afe13dc268801f21960f3c5ef852707ca18247e1899b0546050c4f780a9064e003c03c803a915f2bdc70945c78d262f6c2e38e10913f1a4c6858e0d1af213dc00f87ad09a2189470f850922bd0a4e09d80d301d60a4c435c08710150a4e1e78d0b004608b455b8af7001e202470e83ed1c36284c70642198a3222ba09dc0d30d2603ac43582930022007400a90cb158e04ec27b90c709a21554284889f0432497442a88590c8a112c7a587a107e22bfc4ae84b31acd04ee069886b052600741e78207027633d2563c6931a8e007c3128a5c952b3f045a2486b8106034c349886b0046432c149801d08fe294c54a84f7218e13442aa857f0a122ce487a8af0952b11fc34981bd05f244bc28484d1128e152457b8ef891bb1da43168c53150921d63d0882915fd21ae069869301d60a4c00e81bd05f22adc57b88110fae055c28484d1128e13dc772482b864e01e23cec51905fe44ba3afc51905fe085224dc3b713b646f2069c0eb01a6126c374ce19045a388c17c875e8937034c46e80eb0936164c2b4886b0f3a2bdc715464b8c8a0b5c04588748b27144417c822d15ee0acc3658e1c893700740008e0d0ad2126c70982df0dd23314706449b9846309c7068697198a11f679e8f411f8a3e2424a847d1e5a169424d83ff0a16413a246c5d90b25034e06988dd00320004075864b152a11fc2468a5310562b1c57b8f18905720ac3228ac71e29123623f822d091a373457b84491b952a5600a822d05f22bdc55b8f011022202412987d71112100c59d923721921902529c47f131706f45b2464b803a3b844c586c91dde1da43168a5304fa192a529d08b10221b940c846c9803a0bec5298eea89d73f0427540d3948a034a09dc03b20a9034e46e80eb0276006406986c9158e08b457b851105f2) (ReplayFast.packedGroup 6 0x94c85a879910913d8e7dd8c509ea3266c2934f4d89ee431c30c83f69e7f1a3427c86d48bff06ac01483ed0bfd3cf601b81a09e6b10ac628c827100a242e317829522ee098c1328335121607ba24cc68d0932451a2a8c5510d812a2e0418f5e92ef3cd422341a1852a45dc4bb90890342098a4c9c195151627da3d3c3bd18a1037e23280c701be42a464b40df879a119485180c70f4e264c1e684652146031c3d380df22693cee854858b18d645dc79ac0af032917062c592332152048423a8c6b0b820652797c10102863c962a7841c9def190c5084e7980fa39e2508c237081e18543d788971096201c4448a109cfb195451ac7690d1e18c41e5841f0c4628245fa86b5146a2d3c9214e7b805a0f824c1c5b908d505b62a1858902da260a73cc0f9053d39d62dc8506818f01ac0634b9b973634b2739c07d1fa539be87382609cd300c451786250a0a094c098916d083a118c8a742eb85d644421e9c3630279014e26b8145028606740ac809f07a6014a733c27d01a1399622d886e9773459c087486b82720c2408745d58baa44a21cac019072918e631c8af8899b133431145438c5e2af2266c6170d1a13d42a184d1099a2ee409085b30b2e17e4387454389ea185c43585430e1d398e83991869cc33cd456d4e5d8032005467b4e55803a395272dc019002a33e2710cb97160128762708a1c95bf2b7c89e4b418a2218545a08fc11c41395600a8d489c9300741d14e439dca390c7734e459d3e3a74721c50f1491280e5018ada9c83000c8304923880e248c4c64e3b810e1d4a374c5670dd1388626b90b921e1378e3178038877f021c1df4da1839616426c9c5b301650e961d2803896eb10345ba4d91820e00840384bad806e2eb26c7c02707c136362db85909b1730cc73f4703880e1c0a2ffc4f70bfe3d52640c4f7216d1f363e68f6887431a341d04be981ba2b2a5f3c69119d50e861d08be6898f047c64b43a189ea18941d08383107604046408be9098d2ea634884f7175213424c2c08513092ea62848ba89b0b04842c58f7297cf189427a868d07422f9c41d90f102021c545f4c57d17d2025a5f3c62509ea1a345f3912910760e0c2be85270a87150c35e47eba47241820c1c4e103051f763ee87eb1b0934d6227867e999f41843ec8cce8e6f3a8475787c11b4515962b287369a4f0bf459d4d2584f6098c1d7834c9737004c6cd47659736135c3b24d218102004c3d54d1d8c0217e42c840d780fa035a264c795099205ca68dc07d166d06de03f8cc081bf111c06f85d9036e165268bcdef00fa365a67ac4451fc2161456c4ce7880a339a676c33f219933ae00b840719cf3f1479683ff1e4a41722f6c4070bd9126624c84d499c3138482e4cdf88ee112c33f4cdd8a22264266bc6910f560a8441245c98b9234d2664cacb01b612722ffc849065217fa06bc01301f2035c3c74cc5806a314a660c01318a932d61e684651326428a657cea10c863a6a656c6431d0932a643c8742953b103454e4c9d880e005c5b547cf8c2a3e3428887cf0db908762068233002608741fe4c9789ee00c460a8a97107625ec2be90a3088a26bc3fa8ad89543326c2768aa0991318547e0884b19111d7e0de875e953b2a741fe4c8d80fe31da640c4f50c4a04045504c7780261fca639c46501de428a637c407002e17b2630c09518b709c412f43c9879226941c14c57968a3f0405b4c55881a22f24d8cb631d9d137604089b109ba1eaa12dc34304b5314e08e8062926f115449b4c4b83ca098a2dec11d028616f48164c439d0a189c76a4b15810a02046bd47e78fce323458a4bab97563ba2620c6431dfd30f600d91b887af20a41eb4c39866a40fa51fc08705fa28fa619c01d0036365a576c01715d930b664890e2984f0ab47424c1b8102076260cc20913d9305608f806297db047c7b54be98a9a1af25edcc6113ed2f2e0098ce496a300ac13a8b50977b371c3218dc09757190c7714ba1802e006c67b421585fa08525c9caf71e1d2e4603e8dc697173a5c00d8da29707190c762499785e2265a5bccbef1ec52dde041833f168d2d7e41482d296bb020c19f8c548fe31fc43d74935846e103c49a4b578b160b825a3cbef19a92ce670080a91be52cbe3228f82965b39fc00c8da493ff27fc6424b2b92f236e258ece97002a354258bcab71a72004c6d24a7796c229da586cdef003a37fa4f5c9eb003a3322583cb071a0a00746844b07802a005c6f84afb95f6005400c8cec95f734140098d7295e32bc46a8801b1a012bc600980171b792bb668d801b19dd2ba65748d4f003633fa574c013002e36ea568cd45002636c2566cd190026361a55bc017156d2b1e75f801b1b5d2ade00d80d919e52ace87c8e9494ef306c73f4a3f837a0cfc2b68b78942b1cbc1314a13840647cc10249fd84ea46f24f4c6450c8e3bda4d5c1d91bed265632286471d5d26160408d7292e319143238f2092bf3bd49288ef291871084461495d962e18522a4c6912212152403584d0928704e466e49298c8a3a1246cc6450d9f191c76c46a38d9e1a8a461c08519b922ee3228ed4915f006c7d241af8c0206ba2c3c11d0b0d114e0f3845289d301f453b416d89d205b22a4c68f0a91060e00d81828d7b185c35e489f805e2aca435c4f512e10a0634782808c1b0cb43064849823a27f2080c45f0201)))) (q (q (ReplayFast.packedGroup 6 0x23dc11e8d5318a21ab47dd423d852a098c19a917704ca31ac6538c5105aa3f047c68fbb047a11243568c011a8d08f603e8525115608f46e248f7a2ee09946288fbb0d5a0a72478cf110c863c22455c50f1efa033c0668a64853b356c3218d54846f08dc8bb82651ec61ab403e87cf19f2037c6098d48847b0a740e242379ec631447e087b7046e08f44e18d62847b3f0414a887d047a488a418d167007d08de11b840d103f015406183fc8d5b26cc56d8237081a030c4f343a790621ab41d3803f103e23dc45545bb92b616ec35a48ab827238cc323886f9ec23d2c44b8f5d121520c679a88f71061218609083cf0bfe3dda418c6ad074e00fc6ab8295034231448bb826310962e34132833500fa42146e182d5216a17fc26b8f7a8d5b1ab41d388f71ee2389240fc8f71c391ab647b803f0d5a0e9c79a8f0118a223ec7c681c509ae1582356c3a70d592076042847f0d5f159c32387aa8d5b1ab479a8dc2874f00fc1d385c10d5d1d1666f90a88b8304842e046af874e00fc35788f71a2238947098407024a0a54628825f0342098c4258fbb04ca001419a82852186421426b844b05aa05140c484468d5f23dc1d3803f0d5e1d1440e8eed18a231ac14a8223103d20761d386af103a00fa40fc25f034216a4417884b12ee098c0028119230e06247ef481d98a23e3428884c30aaa31ac14a822312ee097a3a2c3cd1abe353460490591442158422584d70a2222aa357c6af0d5a372a357c6af0e8a3bcc1fcc3f918a11d1635787450896111422384770aaa20742038c511f8240ea40ecdb900fa193a3a2c86f1b72485c62846af99fa1ab603e8f6289cf24845bf84671652163c31a80bb06961d6c8da43a7807e29e401f83a709ce1ab43a28e250d5e1ff2356c03f074e139c3a288f701be1ab46e54745807e3ee41d347298a222d12356c07d171a31421d3c4e7074e34446878d150c861ab21d3c4e7074e357c06f866719f10e9e65a87290fe601f467e82df074d1ca6394864324e2000c03e8cfa8e5334046b6866780fa2d8a273cb7f08ca248222ecaa11ee50fee23f909887db0fb40d043a1852a45dc47d8d24867b1e5c1d0417993b605e218ec031146105f61e68ff482db20bc55040d18c5e1a4c38a816c817f00241844093818e44d201fc1a10012024c00a803f15f62c1c68780bf1a1619140688d0d1cf634440bdc2950d52098a068cd03106221e414a80d11052098c46d8d10817f11948518c97088e11dc40e8d0c807f024c00a801d034200fc6f180bf02f61f6c6a381bd08fe2d946a78631052a23ec2d48b1b04c6352c18083350c8a088443091850ada23ac58e417b8342024c01f8de3017e002400281bd17c213dc00a8019000205ec14a88fb04c60cd47ab88270fda05f40ce87451ea905ee0de8be119fa355c6b2845d052a45dc23f864504c62b0c4c583351ad6218418e8af8817f00fc6f18093002a00740d080bf1a8e29146a440bf817e034614a917711f60cf413140bf802a02fc00a8cf70c5e0a548bb88fb0b52098c13283351eae208440f901b1eba349c366822904420bc4180905b1ac102fe6af8d570a2211fc5208d64807f024c0d08009007e325c18487db0c5e0a548bb88fb105e098c1a691cf235900fe04980150032068405f803f1a3e288c67740bf802a007400080bf0fb635240de8511199e25a46a78b1d0c6a16a418083fa817f005400c8001001200140de80d10a0a189405f8f9b1cb6333c67f40d182f606f4317829522ee098c13283351eae209c40f87ed1eba03440be86cd090a122c0ce822909420514394822082f7357c67e81bd01be333c6108d6a8127068400484e702f6378c6818093192e37848bb82651405024e6818009000a379428886671bc239b40494667852a45dc47d826304ca0cd419e88f11bd105ee27381a1001205ec7348f8b11ee199c4a3868d0a122ccc7d0808720261e2c49a8d0e9f43342c4168e1a9f1723dc5f08fa51c3939a60bd81a100120c24691c62f052a23ec7d082629667348c68446679c26344462884071f82051c7188667163505ee27381a102f60a548bb88fb04c6099419a88f11f160cf47c48f62867b002400282530a0a189432a8899069a20e41d6893f027d05ee0bd81a109ce3d8c8bb8265052a098c19a8009000a31448428f8d05aa05e47078a031a1905ee27381a100120014734817b11ee38920bdc5111ec63ebc5998879067a05ec94688f09f5f3444691d17704ca0312273c1a100123ebc691886b0c5e139a691cfaf1bc6348c0d08009000a3d8c736c29504c60cd48bb826518a242147c682d504ca05e468f8a031cad05e628881c50986135c2aa81790289024e203898d21ee024a691c1a1001200147d78de3192e39a447b8e6d1a463ee66288511152939a612985050c4a22d47cd84631cd2328449f89ae9f5f418c6284fa5810e3d8a7c4c0871f1243521d3c29522ee0e9c1314fa1869a21f48e786749f17387452d8e2499ef005400c8e5b148a33da3a3c3cf0e8d3e260ba8e0c9f0b356c2038ee8946311fc91c88650b4215a426b8439146207c27bdc2851dc93de670790611c29238e23f88e29af7379403f8d7a9eeb1a4c38a83089ee30e8c70e4f6d8d261c544354561805215827b3c48b13ed1586424856121693d360188f4c854b0a9413145c19e7617023ccc0290a0a) (q (ReplayFast.packedGroup 6 0x3fe7c8847724c6111205bc0b701fe00fc14a83fb04fe004428a8e8d08fe068409780371bc6098c3ed833502d206ac74a8f3f0c562c6a097c3fb007e03fc28a8e8d08fe05f474b864704fe0cfc09745158a2a09fe1fd803f016e05f407f85bb0d22068401b827f0e0607c41118d2d063a33aa13fce8d010a09fa2ddc03f07f60a5407f81a1006e098c19a85bb0b9e1c0c0f845cf880a1cda2ddce951a56103435643fb852a02dc0be80ff0c5e098c47d85c10b760d3205bc0b70a2a00fc2e780b70eb23a64042800307f51d6601f85cf016e05f418e8c008e6f3a7c356c519117233522e7c03f016e05f455f8ea91826190c75145bb875a0ebc80691e6816f00fc07f8e8f007e03fc0be8e97034200dc6958511168a3f0405b8e908aa3428483044d38ed21a4c2dd84d2874f020c1d3417d81fe05f42a885cf0a2a05f409c80ff02fa15442e7862f0d261c546f18607a4721756426885917a9173e01f862f0d261c5474681530b931914748455182fa18bc7ba45159e7a03621fdc865116e3a8a1d0c00b034105f679e916702fa03fc01f8de3074203647478a451d190e860be803f01fe378c041827f02ea0a1e28a8e9884ff34ac1fd8e8c82fb03fc01f9167052a3084143817d0c5621f434b827f244611dc4c58ea702ea262c6684287852a098c317872d0e6219d4919901c84af11fc3b240ff9e7a03fa0bcce451d3104be2b68ff281ff05e407f812f052a16a447d826310c20a54317834d075a095a07fc0ff007e05e4143831d025e04843178c6b052a45d48bb826304f60cd415f8b21044103fe1438de3007e05e4097831d01fe00442918b9a81ff00fc14a862f20c648e4413886507420cfc16982f111f645dc07f82208743368c75082a11d5d0c764ca8cae850f04bc1e58287005a119441780c72146111c007875912f50a1e0978179042729e41d04179825e00fc06886550c5e1a4c38a886b052a30841318335042611fc0a986451d5a28b4755412f82f204bc143831d01be00fc74c847f21ae0a54131833b066a378c80c8ff2863b0a1c0bc8551007e17244ca8cdd0639172614a8263066a3a84549831c8aa30a1c0bc8479805a119441790a3088e440c24585b7196a1652143c179050e00fc6978479007e3a6423f865522ce28d46f1898b1d4d11e601f86551d4a00b423283ed09fa0fc420685410a9a277c1bf8ea685b30bf44d0428782f2288c01f865522ce0a5451a8de304c60cd4109847f0ad23eb452185d484273a7c3e88d26825f05e4143821301be00fc74c90d7025d084e0bc828701be00fc16c82131d42423418ec33b1bc50b6669b84ab1a590a7632187a2850f05e401f82871a5e0a7474c842b08f2185214ec03f08ca428c5bf84771c7a020c84c428782f2288c01f8655005a459c14a8a351bc6098c041906314620cd44138cd51d3d05e601f828705b205e401f8607002600fc69b8d310c863d642a84179850e05e401f8b9b08fe39f42e48fad0ad22ee20bcc0110caa0a74111855111f645dc413827b1f1a05e2143c03f0b9e0c741438d9d010a00fc3c9885f0d590a1e23f8085007e1e4c42f84210e6e2654143431d8b9e021401f879310be0c746ce86ad85423a8a18ec31d0b9d175601f8e7d1d590c76042842122ce0c746f145cf8b9e00fc2ea807d0c0f368c2a88f4b1b3e190c7b045cf807e173c6cd8d2d00fa1e3c796803f1d32195451a8e9f0a1e2d122e7c5cf0bab3eec41385508b9f00fc14e87dc8aa318bc14a88fb22ee098c13d833503b6240c16945298d26054a291c1dd08371864035815287f314448fe43ed8a46111c7f0848b0599089e3188301006e089a1e4c08300fa36221d3c003109a01ac20289e511790a8623f87c0853b14a4273417b80060a4a061c455137500fe79e803f018605ec57d8b0710c232d41d3417b8186005400e8011000200fc14e812102f61f6c2c681ab163a3cfc3d38d4d161e0b7c79d82771a96351c2b086450e7e11fc26b86a511de231c19a8863170a20620bdc03f053a030c1508861002204841f08015003226dc680864702f633f2150c86114f2397214ec29d0186007400a803f1caa0a846a3916709562c72150c7db0356047400a801d1a960a840668b1c8543163c7b38b28853b0a7406182a1053a108401f83a790620cee0d58223034231ac47d8799032a15842d891830b210a8623f8421002a00640008e5b19f6191409d8cff1cfa181c680429d818600fc14a8263066a06848b380150542397414e8f5b0f32355a150c0150032037c1508cfb0c863402150c0df0f9e396a149c8591951033632187ce8187033401f916710de030c36f80c3046e0fe411ece170c86384211bcd150c86343a066c03f074e195455380310a0a047414a91771ec6098c132833b066a421416a85510285030e1d3803f046e0334061415388fe02142fe82a11e81033e4a3815305c10336066847f010a1e2c3c78f371e5a26d42e78af313d1033623f808502421752061c3a7046e00fc11e83ed0d1a0484356847707920a4c06780c3019a31ac14a922308362532149c68d0fe6190c6aa82931dc51ab66288fc1211e100211ec3ed136a1a3411e86ad08ee030c06683c91f0a45dc9118c6b083631944a846ad87da26d45ab8f8507fa3f04628423d82420f2477482931ab508de79a83a7007e20c411b917704ca) (ReplayFast.packedGroup 6 0x4ac6f8803f1bde37e406680eb167219142fa8091030637742aa87e51ae504ae01f80cf1bde03340758b391bee19143d7812b10ea37ea095c0cf007e37bc06680eb167237dc8dd8f870a7a424c20f40cd819e04ac6f98dfd019a37da095c0cf025509fe2fb837884cf18d41a58a8c838f099c1f841c39d22005c69840d188960a3a067c0cf007e070c0688e830a523a0c0e38e8f04fe0a1a253c7c7181509fe754869704fe324c75382fb16f63a8a13fc6c71e25071e1e58625038e3a6486b8b311022209c1058aff1d4d071e3128c931d4e0bec6318fc11fd2094a068c03f038e070c06884a704fe11fc3458a2f08923a2415e8fac894f070c06881c7007e3a042538e7f024a138c744850f17120ac442a885909ae3e1c25f84c30aaa3f842238477089616a431a867f10ba323c69444e397f239fc34b87691926310c1bd8d9707da1c1429f854502ea2afc71b80111091129e01f8e810c4a11242538e891b2e345c7208013002234a40d1825308c6104c87a84e3210112fe01f8d8b1a2e000a15ec4210aaa15a4087834b0b2602ea0a6c0850c8e053212bc34322a5070e067803f04ae12fc15e8e8301d63a64042847f03850af625f8257007e071c74384e71cfe0af42f985371b150af615e8e888a6f18d42d4885d075a14dc15a44e79d0239fc27381751c6d14f62aa85690c96184225fc257019e00fc25f8e830a5303ac1868e98897f00fc0e38257097e00fc74085291d1224a409d4529807e3a0420f85091d0a19142fe44bf89ce38dc25f8e8920c214563ec8d26897f1a3c3b484bf0aaa2a0c82144bf97ca111a0e3c4bf08fe0be40e38fb2897f095c0758c6918da1c4c17c8c6308f714447e087d71f1a3ecc507905b097e11ec26144c7802e248a12bc25701a3034401f84c71d0a033474544c784ae298c06844b38bf2122c67a43a7a2da2abc81742d98c5a1dc45ff4257819e3aa401f8e830d8e3a8a0e1c6051d1d0346068803f03863a0418e86150f5e1f5c3d086dd05f22b0482841d585f2318c7e08f8d13c5070e068847f063a1b720a6c25700222072068c03f019e3a0c86b86ba819f034407d80ce81a3033c1e7803f01a23a040ea86910c5a3f9c224871503860c7420f8f6d09a6142428d814d05f206f446e827d0c25070e38a8f610f5e3f143d08f2d111a2a74696802709ee21a428481c283ab3a0474f81d50272013c5f08e810ebe3a7210dc40d13e1075674f831d102d034606783cf007e0344348862d1fce112438a821b083e134c284851d0a3613142aa857324ba166c04b844b002212cc1f840d188fe0f4410d869301a2047c27b8bc10c8a13440ea8ead1d0a142437c874084370c74068416d8aaa10e2068c0310a45033e0b682f502da03440678e8d0b92086a067c16d01a20f3c884803f019e0b6474040cf82da0344067803f0c8a3a141e7910905b318ac4a385090c91033e0b683cf01a24424349862d0e2a3db416c8e9b0d2618ac202869706f60e9c6cd80170b5218d40678f8115890fee1a48a8c85b305b4068821b8c5a1a4c38a852881a3034416c80d1007e05b409c804f07f63a7c2028e810272086c02743fb88fe19144c58eac85b3172474640d1807e05b406884b905b2147c23f8b7c85b31a4c7e28f6102a63c9c7a58e8115fe3a7a068ce9501a23a320b6c03f07f61a4431682d9063a1c546c284c71ee6020c28a8e8b19ca05b45c5451587f60b64348862d0e2a0c747b985551b0a131c01f8643067e220474242d9807e0b6435d8e8a85b30fec16c86910c5a1c547b98555079e188c4d2803f0c2a1fb435d8ced1c6d0b661fd803f05b21aec74042d98d2218b416c443589da26ba1fdc43507f6145475a86431d5914567b487d7063a1f342ae84771496131e3ef8e3e886b00fc1fd8ce90d710fee01f8e8b1d1232b41fd442f800617521fdc03f1f8a09fc740901b1e5a349c7d892811c6d09fe23f808504fd0cee323815285b31c540a9427f984e39fa0bec567108904be30a8519152904ae3bc8dfc81f729e426340df825610d44b5842f01f5034628c85fc816f3f84222903708be366201fc12f016e00fc0d080371a0a101c00480df01a237cc14a8263066a1ab46fd869102fa37f43238cea82fb068401b80df007e02dc0688df30c5e3db4043812f01b200fc06f80b701a237cc31786930e2a404c6fb40df807e02dc6fa812f016e00fc0d0803701b2037c682412f816e00fc13f8dfd02fa04bc0088df101a237cc111829503420f8401b8df904c62bec19a88611bee2a7c6f1427f807e02dc0688df31be237dc32286551bf230846fd82138a3225e20bec03f016e37d40d08511025e00dc57d80011be203446f9829511f6098c0be8dfd067631141a68477071a0df20bec03f016e03446f98df70c8a37d432a8e7d1bf20b646fd412f816e00fc0d08df1006e341409780d11be605f46fe86470fe6021c4c285ff1bc505f605b803f034200dc682812f01a237cc3178f6d010e26aa097c03f016e37d406fc03f01a202dc6f98a5b1bc614448b38dfd20a621c47968b4481a302dc01f80df01a22c1c4f58df1175a14f40928df481bf02dc01f81a101a2002406f8df50612170469140df816e00fc0688abf1be1034605b803f025e37d406880df042504be01f829504c60cd405b8df70aa237ec61080cd1bf9033e69680cf1a65))) (q (q (ReplayFast.packedGroup 6 0x18ec6b48dd5016e004c07c80510852225a20ec0850c5218ec6b48dd51cee08cc009857315461682157cdc109d23552154c10100ce18a458181e703aa46941638629026e08dc0a682db1c5908de16d8f20826f0b6c784410180ce079c0ea814f02e2112c2328265030204dc033818103ce0754080821d829e117c3148b0300620474259864b15b2128463c4101829e119408082ae8303053c22f8171177618a458191a5074e0ae42ff41379c4637243de8d5c8203298c6878de700261b8a05bcd691baa1ef47174067830202dc0c083cb00621c140c0806708ca428c2238093018e04dc23c406780ce0874080891f020201f415442179ce635ea080caf71b95019e0c08067016f2a9c8e2846304a618942828101016e10742fc854d042e1af436089d505ce033628091ad04bd02de553846304a6141420990f50c4a122c64980cd016d019e1e5803103021c140c08067046e119485184470126031c09bc5d900c2180c0898595035604da030c5d9150200c4250904507e2018409f4237830208743e78237003221ca11bc237055f298c6be42378c86298c6c14067830211e410e8067086e190c29a82af113a08da157d0211a360abc715453599f60abc6e844378f5e1e8421b86e91eb62944845406780ce14d444e8237055e38ca29acd01055e3762123c1d7040e082e7e8803a80bb017412f41ed8e92355a0cecb150fe5060610e83cb03020674312820b03da3c1478182fb18820c5a0f6c19d04a6100c10e822d0b8906760c0821d033a2bdc780419d843a06040ce86570a6a00644d681ed008e2a6422941ed8062314c0d582570ac2135c12383eb073a02cc13280590ff20b540f685ef1009195e52e8015081a30a432b453584121ebc321845395ee3c1a0cec21d1726060610e83cb040e060431282530416100c0ce84530c8e429418b4453845a1c220cec6250796082c116862500620b6416b8970830308743b087650c8e1ebc0c087a1211609f411688070412097c00c82650d9a372a0c0c21d0eca191c3b087af0f42114c845827d045a226c42f88070fde00c410385a90412097c131917b0a6a0004132833503da0b54354816f069a0eb412790950ada26644718aeb0302112c3b8819d15711dc68ac8e228d530d1c3fc815d0129114e3b28647043a1d8422987af1f8e09f41f782630d52357a3b2c761043a2bdc78d4761843a1de455686450b4f2bdc78f4067845a1ebc7e3880707de09f487280668a27191c0ee42478b4e0b6432182470a25169e2d38f0e8dd3006400a8cfc87e71d2478740a181022e32028c0310f661eec02a8051080605641f980a10896402a033c0671ad91ae6462849114310ece04086e8851318a401886b8843b00c41e580910e0a075410e8ea30ef23a6a10eceaf03ab00c41e5821d0766075438282070eb207540b88265029e112c3b081731c4a0b6c1448e308ec3075471480c1051238d235cc6b920911d6603782be8d73183450941d583aa1ae47828645180d1d06256841d0c02445a0eac6290062075239bc6290e1f00c416ccfc505b23d82384d0cf1e390ece048803107960ecc382cfd10aa63cc232ac79918a50ece048831d1872267a16ccf871e5a278a10ec0bd012218a416c8b03043a31c48d280950766053c8e783a70c2332542ffc48b0a0219e21d9c62900620ecc3218f828be718a40ee421d840e00c415f85ff029e05c4225846504ca087432185f30c22030410d8d628c2335bc2748dda843b18a430881731f8a1ebc79687b51e4e0f5c6b5821d1bad18463148fc50f5e3cb43da8f2707ae35bc10e8dda8bff0ecc321862900623f143d78f2d0f6a3c9c3088c8507ae356410e8dc4876717fc32a42bf96b229c41d982bf14cd0b6605e809105b21ae63218c068a9f0e9c19c88990a0643d21d3c03108c6117c87a876085b317fc3148b03017a32141448dc709d21ae46ad42898c5a18a45818031029e05c416c845f074e2b641448bbb0a9e227c1718501057219d2381c811104e1c2235cd1a5058f18a463880950c5a14043b98675192a0b1a32acf1105b63c12325c50114b218ae131826f0c270d1c04a46118c521a12302c2650bd117fe31480310beb19140ee45f39e460b6c78d45cf8102273a2e4c0151cc1170604089368b770f446164549879e15222c9c379232d15ce0098e78874b013c1d24551805627fa2a2c03f161914fe1e88aec8a6f30cc596414b81d6052a273cf490125031e7eb80c689c700d46c844cd879e2fb21d9c2ed07651306014884888e711cc01f44bf86f23a0a067c0bd019d0de61c2803e838f047426040cd8c2e1c3a048c0cf1bee00fc0678def019a03ac59c80911bea04e46ee80870c8a071c5f082e1128e37c42aa8509089e10f479c8b4a851f20445e741c7807e033c6f780cd01d62ce46fb8645012237d4349811f038e37c4143c44f1911071e01f80cf1bde03340758b391bee19140488df5027237740438df90d261c4c60b801f09ee00c486385551ea63d04117844b08ee071c6fd41838d1a0f3c31284490999033606780cd1bf904ae5cb85d4819b033c01f8def0d8e37da048c0cf1bee033c0488df1024a00fc6f780cd01d62ce432287b10c2a37747c6834b21b202ec26089eb130a1fca048c03f019e37bc06680eb16721914048868b145e112415e90b11bf502460678df7019e) (ReplayFast.packedGroup 6 0x3b9c772821b1a8d0fce03e8fbe87af2c0c63891a501290ee600f8c851b662c0c70684e91a8e18b414491a50a010ece78189df1e010dc677382fb07ae2344721431385f2083c408880f0fae3e347a5814082af3e6477041418a22055c0aa81c509860b4c0dd815909ae155419a81410e721fdc1b842b3871e4622136c4050c5a1da413682f107021bb428486f722fe2d2a136c20f05662024284888904d90b6e21185d28553407c25d878885131da434788dd0cf62d3c24985df064909ee53d873a846f00bc7b7813d15c2141c1ae8a090de105e600d87e681eb38642708e0c803f007c05480f5178218a40488693218e13dc08f803107963cc436a829b133e059412f8c3717bd043617183b881eb007c054810d01d609ec07a83131d3103d613d80f5003e043401880a901d60a6c4cf80bb066a04a411b82fb10ea3e5422c88d10ad218940bc4237846e3a7a13dc01f01ea059614d820104bd04368a8810c823711a44de410d803e081c08686250a0a094c5538177095a03ac3a88449226d043607a810d24de007a086c0f5003e046c14d899f04be45ec1a4827b00620ef4160810d1e8a00243d3849b1f9e20e40b283f084032a1446e8bba823703d400f8207006218a4581829b133e29641a4826f10ba469417190490512046c0048f4481eb007c05480910c523214103801f0152024407a81778d1605da07ac0f5003e02a404886290062271410e820105522cbc71682db1c450806018801f0152024431480f51606271405d827d04020b1e8d2864a8403080423f82c7101a35740618cf8858f11fc16d880d083a030c67f420184023c0c780821b1aa5080616d841083db2c0c32541778a0a01bc3cd40f5803e02a40488629190a03d400f80a9012205c4137814f1072117c0bb8629160621741d682e320922e5425081cd0b06122c3b685ea839f18a42a740fd85c6080207ac01f0152024410380f501fa18a48d28b0318e2140404a83490ede0c2c0e740fd81ea007c05480910c524694037801f00622c0c63883f3012903d61d9801f0152024431483cb040e0afc0f688150c8a0b1c88480f501fa3434713821b1c4903f616d8d131b0238c41198cc100262cdc20684310b9a142c2d0829f114e137c07e89f4858f0ecc0f68645040e007c0548091057e18a41e5910908523574274840d058e27c46e544298796007c314910905b610766b382c789d2374a0f6c01f0152024431483cb058e07b470c42c7803e02a404882c708220b6c6df84e91aa510466ac84e91b8907b688481ec8767007c05480910c5200c41038b03076601bc8d28c71012a0d241f9830b0a021dbc0e7c39b039e1df430e915487e70d24314868f0ed61cec39a88570eb50ece16383b3003e02a4048803107e617cc71386591a190fce16d85f301ea360471683ef8ad2173a1d9c2c7040e007c0548091057e1c4c02383bb07660b6c65c822f1e010ece6e28c771ab10b1e00f80a9012218a44e24201858e08040ed8254858f09bc15c8953197d0aa670c81ed85b6387a0eac2290ae503d66f582db1bc90146280867a803f007c8a88051003e03d405bc4f7125e48ac3148ab5023e0f2c59e81d5178602da0eac4f7023e00c441d8a79135e04040b240f580a2007c31484f7125e48ac2568ab503aa03d405b41d581f601420c3c83b18e502de5db9179095a02da080c3b5135e06e4194814481eb11b48b48470816f45e4917914c803f01441e58031003e024408f8f31182a02dc1da83bd075a2f8427b829b133e097c1a6856104f502de5f084f7023e00c44f787f51fe1007e00f805117c20b1c556401f8796014408f8031003e3cc45f080b70201007e0288be101f6061c10381d51ec23d2c1f9801f007603d462982f915fa013a00fc05117c203ec0ea8fc51e5a13dc08f801f0c3213448638c250bae314c293860915021fd4260922e803f13dc08f8031003e0fdc817861d0806104420983ff07fa142423b84cf229a3edc04b418780a213dc08f803107961a4486382a90842061c79886d515f206ac0d681891cdd061e0288be109ee0aa416384210d22431c01883cb040e07b436a803b030e2be2163c6450c8e169a154c051023e13dc34884d10a3a146c8638be100620f2c1548f310daa16dc04b82af0203075408042af95b22f42154c05117c203ec0ea810100a203ec5f081d503db014407d811f09ee1a44268851d0a3614248638ab50c2e00c45d48fc508ee3cb44aa83ff08060fc488290111862165c25791750cee14040ae882b0b5907562298643172504de62c852682033d843d78f4b07de07b207acf071aaa1c6478440678a4e133a028c03100ce18a40f381d500a203d405b81371606267c157833505520402157c62900622c0c52c8c85133e0a6c1d682e3069a412408e832d023604f40a1818509fa1ae407942a98c52192c31482d911a608de2b4921882033554119840d0b8903d6033803100a218a458181e703aa469405b862918e202541e58b3d133e0b1c1c580f508ee040409bceff1e2e191c7c14101826e08dc2b3913c816f0f2c018870480a3019c0f381d50c5200c408080511dfe3c5c2898e2280a3040403381e703aa18a40188c8500a2386c36f8e2f076635f2028c0670c52321415481011606079c0ea8031055e021420e811d0c9629641718265209208a4196814309ae)) (q (ReplayFast.packedGroup 6 0x3d408e802f003e067430b86270282080c21883ad0536267c202825f030a11dc33487b90bca135c1ae8142840707f4171805c833b2c0c22c820f005e047407a801f040e091c0a0819d0c960a6c4cf8a59080a0b8c1018229065a433c0a1849b09ae18b411787b908ee06120cec459005e04740a0820f040e06741018a13065a050c26b86e0833b2c0c17184108283091c22c820f01ea0c4c0a0864708b206741894247805e047412344fd8bda3432274c275073a2b2c266c91104bd132e5d0864715e112a62158b111779129e1988b050b79126e4b888f088f719145698bbc88f305b434140fd81fa46f2234c02f05c61834101431184ea00bc0d58bb1160646841884397a34a1042159c273222508de2238fe11072122c2528f6e835b06b41cb82490c4e186c30c8617005e003c11b8468849300bc1da815d13fa0d6a11bc2b30492476404a823704e6462a1cbc2e903fa1a0a0d6c6270c3600bc0078479049211ec0d6824b02ba16b42de86090a8e01e43fc8040835b189c30c8617035a0ace1cb82b2835b189c30c861723b202540d6823688f709240178627231a097c13183d50d5207dc0ae85ad0b7a18242a3804100f111e617182e9077714041ea439b8776205402341eda34a07b20cdc39b0336064c3ba8d8c88d300bc8c6825f04c609d41a68387173246f2229c5f90bae29ca0c2c67717760d5c301860901e6141c0c28144886300bc50d841183ca0f56315825e877f2b5c04a435d86ba0c8c32e430f95c216f20f6c02f03d90976280834d012a09bc12e42838a0218b43b98051099619d213cc02f1fc908be1768a7116b2189c017868918f61e6c49d828282db00bc1db83b505d209e45ad41419ac6258478b40fd949a172a07ac0f505ea03f40a0816d01ea081c10d87470c6a09d412f8501053610c210dc6bb0c8a0bcc045416d96aa03f407a8139008e0504349811f079e00bc095816d1af2267c798833517420be45af85d482db189c08f86930272011c0958dc30c2e02f454d81bd1b8a0a242a4827d0a12198a0a0c16d01fa2d5407a81390c4e185c8658693023e0f3c017801f0282086c4cf8f3105360d1482b81b904de07f44a986d5027a13b4191835d11d604dc5d98c3f0e5e122433d421b8e26308c7098e111aee19142e7822f0aaa134c70a4141803e03d409c86270d26047c0f3847f02a619145038ccd05f21d7c0de8141225e14242a4416d81ea04e407e811f079e00bc00f804716aa36cc1df816d1c1a3cc45e58d4682db007c09c804703ce332c313861702da1d7c773416d817a0a242a4827d0a12317a07ec0f5219604e46428b030372107434983cf040e086c18780fd102a442413d816d210612a20b6c0f50272432c349811f005e007c23f816d080a14fc60587b9109e135c79b89af17a630f40ac8509140a33ba0b6c2ad02da0f5417d8cfb238e37421eacae9095105b600d8451172e1c34432816c861f086c07a90cb0272321458181b9083a1a4c08f802f040e011c07e83bb08a60f5413d8ba108222de47dd830f10223ca2229c12b1af1107608f84f918210f5607a862d1579086e07a8693079e007c103841d01fa44241ea827b08a63854709821b1a11114e00f820707aa047c0a9864508a6050213dcb0304f5114e6a5821b1de5050600f8ef481fb432c09c8c85160606e4349811f079e00bc79884cd1e7e063407e826f0282080a20ec0f516062af4349801f040e18b41ea841d04f70f5c1a4876f04f50f5608f84f9128e0bb4361879b0b5a447a095c01b02550ee623f87f3173e0f5425343139c3236fc136c07d19c9083e00d801719f1055e1dc90d881eb00bc00f80f50626189c8128a710452055c2348b2f1dd5055e1898a710452409407a802f003e055c2028479080a081c13690a5041e20444258781219e37320abc6270d163b8417c820f079a055c63187a10e0a2a4477787d71ef2349c72b431396aa0c4c07a801f08a60bcc37d8dc888a71bec775431396aa0c4c20280f508a611e677f84791b91114e18980f5040e114c8528c6310961e046e58a9b1b99114e07a831304da18b4119847b1b7e114c67c447b8f021e9442586e688f30be400d8b6b18c50c4e07a802f003e3b8417c83cd19a621ec6da826f04e6217438282e31c1e13a46a491a502ba01ac1894469880a09b42348dc91e2a30f44768f2a88d319144ec87e300360bec6e6431388c246f2136c68f04d903d607a868b204a29c4176822906250dc663e8ee686cf254c62540a38036028c3c541418c1a095207ac713005e007c0a0852508b203d2147c35b0a0103d6103830b0a2203d421082f919a611bc59f828f1dea257c779842506cd0a3e3228455165636ea07ac511040e0c2c17c8c7d1c86246c7738371193e328c772841d119e235c0358b3d08f603d20a0c28f0282101417982a908d111b613a8a2a88d30be43cf8cd31ba1050600f868f08d20be466981410c8a059470841419ec242fc3ea8f4b1f0e0b540a04469884202f423f892b04fa18b4144428f851e1166288864888a7410c3b486690cea0a641dc828b22ca0d6c04a443786b6295a147c01f051e31f470682f918c63f047d9829b142d0a3e531828e88630d6c01d43b984b214e2147c01f017a1c4c64f8ca307720be423d8617051e0a22154c4050c8a276491f8001055110a623b8ace883b) (ReplayFast.packedGroup 6 0x18b44ef8ed082f3034c10c862d0c5e3afc2878ebd060e0ecc75b848f1a7205e429b80de82f3008c3178eb70c3a185c581827b234a3b04325817903f1123e2878cd916e90ece3178ebd060e36943168ebf0a1e185c1d98e7f08b237fc03e8cc10c5e3af41d98e7f1d76187430b8d3904f61f3c21ac6431d810ece317862d0d7e3afa183c62d0c5e3afc30b8c850d7e39fa10cc62d0c5e187c30b8219143a049400d801d002e0c6c1838dae863741546428091006a34a210cc62f0c2e086400d801d1b5a321474342198c5a18bc76d8405171220f44278f3707ba112c10c88bb1d8d0866316862f1db6238422240d3863618b410c806701a63be474980a91df60ecc7e2864701823b921d9c0d30636019c749822d0c5a20d477c40d38c3e18b418d821900ce2bdc0488e950a1e127c6958023006a2dbc71c860b01a63a5c17f86328433019c7478eef04323bb218dc0670c5a0ecc21a8f191d4a1014054822d1e360a347808647112e3f14444831a886b0ecc033862d086a123c0488eb11d66143c5c480eb10aa3a747c3829b11461b22247c405015208b48678f22886b019c21a8add15c608b40608e9c886b019c758801d051a306478643b38fc218b4247840507660a340338434891f019c1868405091e3f044258435080a00748618af30f21123e2108067114e185432390d711223c7221aca9b1d4d0c4e12f867905860c4a164cfd1091e040c14d80350e5e19e416480f0882b098c8da8fe0846f098c11b8fe0837f0c243cb806b0869051e0a38e088247391c72581bf1c9d01d6010807500e2057c09184150165152e70086671b4d14fe01382d88a6b1f3c766453185be2f8476342af8d222ad486380fb0622185c2298609055d1476284882c8a2734fc4058e048a173b145358ec6884f147c213896489f7006460d44e9824240ca265c11f09f21a3436085ad23d106e66d48b111c0504060dc825300621284878814502020bba254c4a91bbe01f46c344a980fe2dca253c4e11449121e0d5858b132511ee0d58029183e3cfa0cfc0db0216067c0ca4479981a3d0c29890b50912260a22bc46514d10b961b185d084233f143f18f2d1e4e08a41088abb04fa100c22b41798ace05e2135c68b02e209cc137814f08c6117c019862710ba0b94623832f0d8613ec1358ce31875117613586bc80bb189c02e44599fa2040c247899f053631c41a8831280bb0094638844300ba0d9e139836680bb017410244438496311a07ac27504c200ac02d80f4886b16243498abd1fc225cc3358732886331c4012825f04c2469c49c82048827117c498816c81eb0ed44ea80f480b73214035912d212e09d401589d506c607fc02d885087a710347e087b7103d0f0624383c0876f2dfc594858f069602ec11bc6710ac908c62be908084371864642407387c601ca101c7af0fe62e5c0408046835b190c36b41798ad6011a0b6c3f7205e104c56c414180660f82095d07314e903d61db836116b5019e033812b02da050407a802f003e06b413a909704be05e419a827d030a08c20d6c0670c2e04ac0b68141023e03d4017801f0d7606144d283d3082205e48b0843104de07f411b8441192a19da033cc850256019c0d6412b82da050408f83cf01ea04ac13a8c0f06b6086c101868284370acc1dd4179823e26941e9868280cf0504581816d234a31c41eb802f0c961044033412b82f218640b68141023e03d435d84350886086c095444381ea050408f83cf005e3cc436f82b30776319c17185ad0952135c00d847b011510d607a814102da047c01789a508220f4c34181fd046e09242b882b90c2e338c02843d3805e075c174827303fe098402f83d288631a0c280841d83fa09220bcc16d02822c0c8d28c7107ae047c1e7802f1e6221fc325841100ce0e6c0a080f5005e1b7c17c87030c1e05e43eb849b0aba3652033cb030282047c8e7860f0a020c4c8b0848b00ce338a208c15f072f047c3008434837712743fc81bb16690d764178311823e11720b6c3110282047c1e780f5005e007c10386bb001e0e5c1ae8fd102da319c2658fc110962f5a1cbcfd103090d767e8899f16360cd424d84050d590cce3a28a4a8257011c0958bbc865b16dc4be4313888a45ac257867886230504103802f023e3f6a163c4f916b229c4170841d0d1a1b141b691e2848f11fc4a0424588a219fa10bc4d714d9050600f80f50282085c77886c71dd5085e00f80f5028231f410b422f805e0f34382416d84ea425c82a816d04be1a045f484e8842f061435d420f85aa07f432941ad803e03d443f818593d22eaa0a8cdbd0c8636da0a0c0f5005e05040a88275035a061430d806b0d06003c101d19500b2263a0d6c15104ea050407a820708f1061664281518282116407a802f035a061430d806b1e62085c35d8151040506160a0845901ea21fc0c284430407373c3218dc8835b050407a802f045e06b403582030536267c8bd834d075a03f20d6c22f01ea1164107887f1fa206b46e48eff01023392117c14108b2085c1078ce4835b19143218f04830b39c43218e6a828305040c2819d848a2c0c1cb4185840e0acc0178141023a03d400f81850c4e06b418583bb05c6092c0ae84a706650616017814105660b1a0a0c11d005e007c0a08275204a13a40d5839d0622080c7b7813d0a9639d20a0c459041e))))) (q (q (q (ReplayFast.packedGroup 6 0x1242fd88a5006604d4096922702e200cc0fa85f123f601e41f188b48197073c024409980920264065813302aa1db40e741558c3a01240aa81ce811f09640478711161105562fb858317d504ce3178758819701b4316862f00de3b2428780490c2e1d6476380cb10e2232447a40cb80663e7c26b902f0806277a04cc71300de0124019806d0c5a18bc30b80991d9231fc69d850f168a213c42a888b1e963e1c4668f9f0986135c81783f7095a3c943ac889f1d8e0b541e38c99149241c4168823b04720d4c17b8132813301b4024862d0c5e229404c8daf19e6143c5a288551f0e18b431788a51b5e143c019861d0c2e3e7c26184d70aaa0fdc231826b1fc219ac5f5409980da0124316862f0c3a185c0a78033013211646838e0900262a440bd807f1bbd0266225803302e22a4413287bd1a86346403ac515052501be037806d0c5e18b402480330c2e01d4292830b0a1e00f401981e705fa0a4c3ec882902aa335416782d5069e468c8f88b4d0df21bf40ad406f80da18bc31680490066185c03a806f133a34fa03ac6171dae191416c406f881a108401981a318ea21547c38f9f09ae1d04817406d80de0004317806d0092187430b80751c96032c6428da9002634f43ac8b03234a0f5c638827b1da60cfc0698ec3214e27b44cc87ef0131034e0a781cf239e1842065c62f00da01d4725806f0c5a3b44024861f097e006400a8da91a7a128c76180c114a6380a060c29b133e32f4305407580de0044317806d0092187c30b816700ea12fc00c80151b5218dc69e84a320663b0c76685f51c0501d6037806d0c5e185c6428da9002607b469e406f8c5e01b403a84bf00de3b3430b8c851b5218b430e80c108b2306c76140c19b52380c0dc807d0c2a07643218ec315223b4a037c62f00da392c30b8075097e32146d480490c3a030476181710d36053c1328e030372112c76686150f7a190c69e8ed300de09ea060c62f00da185c03a84bf190a36a403f862f00da0764766407580da18bc03a8ec30c5a3b4462780c11da6032c2cd8e0281970a6c4cf80bb066a392c66a808717dd0306036862d0c5e313c03a8ec31da2012432389ed17f617f430a8893081a380c7e08e4b1a7a0a6c4cf8481006a3ec40c5834080eb01b4024862d0c5e185c01880750d3645b470183a70a4a313c24584b31fc2392c2aa894f0b06176c0de89dd1da6471438b40758c5e01b402484a31b521a6c7018ecd04d234f451d8a5480db007c024c0c100ea01b431680671d1e02a47788eef1dd6190c02440c180ea18b4036806701823a540548efd196632c4069869706e2191c2b387af0412000423e40c180ea01b403380cb03f202a411682fb01820c5c16b8ee883f307e41588e9683f301d4036806703f23a32065c71300ea01b41198add019508ce060806c8197019c746822d05f606143f140758c5a034c03683070c3e0ea403a822d0c3a185c20280cb051a101411689330412135c42c884d115244fc320831b1e06448c3ff4075860e01b4033862d0c3e02442028233061a0b746ce807520650c36033852885bb01b403383070122187c31683a90d363a6486b82dc846718b4183806d00ce3a9c048861f075234bc3a6884723aa112c8f58e99061a435c7e2407580ce3a9c86782330b26019c0488107001201d21d4c067003a31745f980911d4e041c01a9033080a01d603a8229219d0c1e03680670c5a187c0928307075200744c08ab3206602421d4c30700da019c31683a901221a6c74f82a91d590ea658f806c8637274411682d50c821bdc5ec43079712216443a806c81ff03fc3f942b180ce024430e899f057a0cd47ca41f980da019c0bcc69b012103fe287911a819f0aa4726406d82f2034c316862f0c3a01b406780ff1d7e391c5488ec10d66190c75d40ff8c5e18b430e869b01fe38246ef8a911c160ac426b850f0c3a185c31e81f9247e209c467871b0e3e1b4c57382d081ff18b431780ff0aaa187430b8aa9088a112c1838c85012200740fc8c1300ca3b5c54886431dbd0c1e0fc83f31b5d07e62878fa9171103fe092862f0c2e111c7f0844b08ee19bc33f917b01fe3fe47fd801118662adc221864b1b0d03fe7f08477088e112c30f8617147a0c6a067c06d03f205e409280d30c5a18bc30f86170d36033c7048405010603fc00d801d002e0c6c6d740cf82ce30bc287812502ce1a5c3f58a87172e004400e8017001e033c8128987031a0ea40fa805f04e647420fcc06d02f218b43178ebf0a1e1a6c40d8dfe81bf190c474406d82f218b431781f900da037c76480470a1e3b14183826304c22e243d288551b4e3e1c0e343078696283476540df82f218b431781f900da037c28782a91dad037e03680df0c2e3214317861d080a269c18382bd14650c1e7248e8a81bf18bc17982a91b5501b6316862f0c3e185c75f8e471d6e143c08e80df1b4a02046608d390c162b546ff906911663b0442a834b00d9037e08e8c8520aa39fc06f8b61006a37fc2c390691d8107e6316862f02f205d475f8eb70a1e228c43888791e5a20a44598dff11aa267a0bcc62f1d72034c0fc81790c5e3ae4202861d0d36380c60980ff0106392c54882199d9a190c76941798c5e3ae476181790c5e3ae406981f9803600746d49025097d05e631789d91d99034e31780d302f23ae4767862f080a) (q (ReplayFast.packedGroup 6 0x12417a801d07a22afc86c826114563fbc12f828b001209f40518ecd1c96380c091842900f5049e17a80090d3600c40dc815a80c7012405183b705ea002434d80631d9a38147268175024e3aec17e81b9173a3b5a031c04905ea002434d816d035200c4031803b037245b41d38103210106e651786190e9609642d141a985ea00240d482590e9506a617a869b01220edc00483cd04c60a640e681230c321cd439d85b506de06a456190e70a021adc1f681611065048e05183cd173a4004627830b0a4a070c091416d85ea1a6c04883b70012028c1e6806b0f3a2e743118c4f061614940b681230372098c14c81cd0387068c7018b231da106e617a800904b21cc433a92331775068e1858c2f02ea14aa0b6c06b000e0bd4004869b02b745b422f8103046e09648d6410388be11048e040a380ce03aa024c16d0346040c024806702b6073c84b80a30c8a070a051c0670252369c03e81b900ce369c0a5919d004a0eb41eb82e306b601ac13280a2839f0eb41a583d705c601ac12441c39b560bcc0a581b98c5246920adc1a30092019c0ad416d809205b48c88302836f3934322804682db01241a2816d04de295a0d1c04907d2068c0d6c16d0499068e024818b876a09040d0862f044645dc14a9167000a088413a831f02f30c8c8de416d868a252a0aac9e1043e32142394103870a01240338a2b053609d413783670176056c081806b2349040e59e861b08d1012608180a902aa02a4048899f066a0a6c515880b00da080474f80491d3104b616f812c820705b41bc813102f219140c581290346436409c834b02063b0c0d6814b145e3b1c29c86bf1d9106b6202837b0b0e369a0d1c3790c8a062c0948131021e068c7618693023e06b40a5801d0c0d06b608f86930c8a008c098853107c213dc5458ec709a200640de85091b4e1eb410a8ec88347191425c800903463b243b4817502960f2c517841f221228245fa86b5091a2a3a0d1c4b9001205d435f814b145e3b1a0c5c37918fe320c0988a2b0536267c40580bb04020cd4761810f1d9205d40b486ad0d7e26a424b853315123e4a0bcc16d06f23b140bc8e0514560a6c4cf880b0176080419a8ecd021e3b5c2b48f9282f30de40b68ec5026202f40428179021e436409c826500121ac40a58a2f0b0e3b542728daa82f33b14042847f00461ac40a58179003236ac4c58ed70f5a29147664179810a166c0f88a310a12100c5db8ecc82db0de40adcd3b0c8a34fa0aac06d1a59052e75d86451d6d04ce29c826082633a143228e80825338143228e00824f49c428881bd170101b6033806d015219140938ea3079e04e40a58087003e339404881c30182275a093c06d0152019c0488645084228ac14d899f01760cd409485691f2a0804756406d80ce01b44ca86cb024e019c3588994824f19143238f17079e1084033842d010a021c0408d691c5e049c2748dd4824f013c73840df810a2e4204cc01f1c2d01d600f8ef080df02a400e8015003e3542036c01f13d101265a98a1e8013012400f80090d36012400484a3013201b4316862f0c2e01bc7048daf003201f4018800310b221e44f1406f80de0124004809900da128c317861d0c2e037c03a8e410022006436b82930c861f646d88a911a4e361a03ac4a90d66190c03a40df8a1e128c31786171aea006413480311c8203142548d07026201cc250816c80eb01f45488db080df012400484a3013218bc036862d1dae36ac00c8e4100cb01f434d8e0480130024317806d009218b430e861701be01947628ed71c0a143c255847f010a22cc76c885310aa217c7c382bd08722e9425e40658c5e18b4024806d0012026406f861d0c2e01bc76480650c2e18bc3168ec91c0201d402380270dae040e317861d0c863b2c86c834b0176161c4434075804e01d2037c62f0c5a012403680df0c2e191403786851c1101be322813b100601ba06fc099001218bc03680490c5a187c30e861702063b24032812701bd04b64cf86a71455037e762804701be3b2c013829b133e28ac1a28f31076232f46784127806a009c5b74103813218bc03680490c5a040c76b812709f636ba093c6450c2e00b416c4103801218bc036861d020619143238ed9057a267c19a8f92820701b402486170ec50266004862f00da012431686171d123a1428780991d02191430a8fc1168a200c6944099801205e2037c2251a0d01962878d3b0b8e2d147638855171e25b2004c06f001218bc024809900da18b47648ecb1d8a00cc30b81ac80130124019806500e604c400484a1125d0026317804900ca026403980330262053c2318ad906b21174036862d00122294201812d0aaa040c7f084770266143c87e812710aa3cb44668fc502aa3b5476c871b20e10556452864315a2382c03e878e8267350c76b829d1dbd04b636d806c824f33cc6d88c571b5501960048049114a0264036862d0c5e049c0328d191c9a394c2878c56824f049c0968d451dbe2b446d8850f00fe3152096c0df0c86350c6468dae824f34fc76b8dab0a1e06da004c049006601b430b8009205e05b4201848b1fc2155451940cb9c9e39340b98e5280e7122c2c28fe0801318b40248617019617ec09684591612229401985f1026600240938073029d04ce82480330266017c0eb413396122294019813d06da08748de412d8c2e) (ReplayFast.packedGroup 6 0x49aa020c05b00920264036804100b6012404c8ecb00ce024c03981030122007c0c2801d0dbe356c17c8ce518ce415c06f87d704ca09dc13880f68127016c024804101323b2c03381030122007c0c2801d01261b7a04cc0490082016c32386431d8a019c08180910dbe02640c2801d02da2d74039416d80920104323805b0c863b140338103012202640c2801d0dbe05b41368dc082db0124020864700b6190c76280670206024404c8185003a35542d4825705f2319c82b87d704ca03de523816c81330104323805b0c86007c7624073809e002401c405b86f245dc02d806f0f060ae2037c379052a18bc83c837c80b70124020837922ee0a54131833511f618bc1f4862903ee0614110840506021ab424d40418082016c555837880b701240c58041034600841e68705141601cc10c805b190a183c048806f01ee06b4132809900ca020c3c78b631e66406c16a811f1a4e13c40c041ad81ee01040c581a300420f34024870500e6086404c868281ef010402d8c8500de01240c581a300420f343828a0b04ae09dc8a9917b06c6019413e80b1010606f407b405b8092062c02081a300420f343828a0b00e608644d28065010606f40d6805b04ee454c8bd836300de09f405880f78f1e03dc58941ad8092062c02081a300420f343828a0b00e608644d28065010601ac41784f10d06099413a809100de3ccc3c78b6305aa406c1888d270303132c76d4073831601040d1807304ea03d421b407380de01240c5869b141601cc5c3806480e7062c34d804103460084417825700e606ac08e89f70aaa15e404b815f0ff204fc16a84d709fe3e3c1778335075a074c24e40659ca6190c7264041837206b40c581811b563b340328040830301240c581b9035a1a6c50586431b6201f47698041808201bc53e4041831606e40d181810081034e8d280d307ad01060dc818b0092010406686431b56006c75d40cd9b62006c76040418092062c0dc81ad034606fc2428025001201043138443019a10c2020c18b035a06e402481a3037e11dc0dd869b090a01040e181cf05aa275428083bb04c612a419a8686839f121423b80250d360024066825f03fe19c428082b3095210c44128c4f0c320ddc8c440cd84e60ae406641c38806092c0ae807883771a6c7c881bb0952135c15983bb05c604742d641bf804a00242228fe10b6611d42fd84ad096212bc8b886770ce60acc1dd89630496110c03c832906462e648d141bb8f72230475c41b9809206a61bc83e9035217ec2458a5e835b08c40c580490352068c0d68103012206e43218e0b1b6201f401180fb023e0e5476041b9835a040c048818b009208c40d48dab01f601d475d8e211c9906b60c58049046206a40d1822f035a06e46d58e051d7601f45b441b9809208c40d4818b0c8636c40d181ad1d82116c11783f31c1506b601286290826053a0d1c049034506a61bc862f22ee0a5408091cf0572274c3bb41a39a8a190c69f418b80ce040c0378873012105b635481ba8133048424340938106339203ac11f1496162c854848517b501be081809106f2012400e801902da190c049806f003e36f2037c16d0c86040c048801d00920de400c8093013201bc008882f0092007c0c58477088a3f842aa8c7d00ea0d7408f858b193613b477e8e5f02be04fc28c82ff10724854859418b8092062c63e80748317012400f835d0f9a3bf2049cec11b62351423290a30126031c417818a82db040c0488019003a0de40b68d3f1b563aec41784e708ca428c063818b80c2111a0b6c1030122006400e804902da007c0a8416d8206024400e8049003e08f40b68c7d1dd505b600f835d023e3bd4243851905fe396459d81bd08661f4c5b884770fd2399a0b5c3fd106e18fa081c69b00920c7437281030d360de4024815b97063b2a081c3790092191c036c64500da3b62024c04906f2012405fc18b00f5028e03d824104ea478203dc3e90359018e1e680bf0aa206fa024c0630092028c1e683b700f609841319097133e09cc14c850105c6040c0ad806b1ed6092401d415b87ae11a41658d388207425c0df8009079a18a40a782370c461cac081407b8092018c17a800905920d241a283b701463fbc03d815b07ae2e7468c8d07164a350a0adc02f00d6075c01d810104b20a3a080d079062501ee17a8009005e0b240b4872f07063f84035867103ae097c01d841d0571018e031804900f604042228123888e19c450a410185ea0edc051800902d20e0c1cc87690d36313c292815b0eda02ac091810082d31cb439587270829048e1db80a308c615dc2df84670346105429b84a91ca20cd45a341018732048c2aa8fe1246611dc338826322f60cd408081a302d23942080c46507ca04020adc30b1c96380c87d8ed082470c2c0918ddf1f4e271c89e412380d60f340918011001e00ec0d1806b08ca0fac0b58ad88247130c43c9067247212a42328c2e80c7018c03d40e59daa09a46d6407b945601ec04840b58062097c23290a307da02d454080e480f7048c03d804901460bd4130833502da056c69e8ecd147214bc6d4416d9d72056e83e9270824701ec024825f05160bd40048a2b21b2028c13e82611fde056c75d8e471d7237fc93881230f862624567415ba1b2028c12f827d145e393c7038ecf010649c453e87c3003206443ab8dac80f7))) (q (ReplayFast.packedGroup 6 0x13402483b7009e013417a8048809f0124027804d00b60f34020803d001201946ff8e471d7201b40088a77162e21dc84b821b04ea32141f6882f0b522b3c12f8601023219c45588bea80db020c02d804d009e01240018fbb0fd62a1c4138ebf0a121a3c5ce876906fe0e0417882d3066a1aac0994065801201340248a2f00ca01b4048817104e618a41c18169145e053c420845f238204040f1808f236901b602784a9008200545b180e50b9101960268049114a02d423290a30246049a02dc049009a016c02783b7008200f47e88125002e019488084a9124501960248041007a082a02dc04d009e0124020803d1fa20edc02d8e031c96020c263405b8092013402085892496442a026c04f009206a40268065008200f47e8805b00da086202dc04f009a01240d48065023a010401e8fd114160264045809d0122005405f809300fa248c7af805b05aa00c431285051e5e094a05fc11d008200f404fc0291fc9024e02481a9009e024a04ec04f009a01240d48065023a010401e8fd104f10266020804f009206a40268065007a3f4404c8091043a016c00b84e10cc9026602780490352010401e8fd114160134032801516c622b403e805b196a024e6d586431b61022e02481a9009e3b743218ed480db0ccc07d805a809b059c02b804d009e0124020803d1fa2282c04184c700b7013c21a8eba809b059c0278049008200f47e8805700b6282c3218083009a3a1400a808b04320cf4036408b808201240b3805700b6190c027804d1d0a005401e8fd1170e282a026c041009e01240b3805700b6190c01e8fd11416079c0a7817101a2013202dc04f0092010401e8fd102ce015c705808301f6086402d8091002a29f202dc04f0092010401e8fd11c1622940a7817101a236c202bc29511f60a94037404f803e015c0248041007a3f440279021193a005403380eb20c608f202bc049008200f47e8804f2042327400a806701d6081c1e68057003e08f458881510076416202bc0410092013c81080151f7608ac02b864307a6379a02bc0411f76019c07583d31bd9013e0338049008200f47e88090809b3a144528daa8093012402780bf0099014e11081fd02f10136020804d0092013c02b80531d8a016c6d38275190a425c81290d90c520cd476381b70296103c0418017144e2ebc3438fbb0d3a19347cb405b80a6015c024804f1d8a01040268089002601f404581b721b204e413280091f761ef4463844b233a194402d88df145e0b5426b86a51d8d022e020804d002601f43c787bf0f161eec07c808b05aa0274343408b80820134009807d00a6015c027878f0f7e1e2c3dd80f900b61ef404f81bd17e1016e044844b233a0ce4824840303a90136024804f00ae014c020804d02520a6c515899f017609d419a81b71b4e004c03f8fbb104e059466a8ec8809b012402780570082459c1c2829515560e6c1318d7900de0cd400987691f76013470f40578092013c02b83e90c8a01048b383850c5e0a545558815034223ec03782630016217439683350c46090404582210026265a02bc0530c8a013c024804100ae06dc043805b02520a6c515899f04ea0cd46d58b37104e0b4c10082fd1dad016e029804f0082016c64286290296103c00b81f080b701040298057036e19140278dab0026105c21587b5104e016c1328261009e00bc0298041066a0b4416a8b0903fe052c11488ae80b701043228dab00261ef422585bb1d76237c91584d70b423b3202bc0530c8a013c024804121b202ec132827504fa0a6c6d581290f7a109406b404f80a6012402083790262015c027810f21b202ec132829b025202142e4404f86f2013c02980570c8a00240208131002a0124043805b145e01b65b18ed480b7015c1bc804f00a61914766805300b5015e1bc804f00a63b1400481310092015c08780bb053604a42c38041002a369c2a58e651d8e28bc75b405786f2013c0298ec30012012402b8ec7145e016e0ba814a809f012409c804f00820de40298131002a016c32280871f761e2c3c788051e6e3cb40368b191da901b602080530c8a00545798be11d75016e0248139009e014c1bc813100823b1402b8ec717c2251c28e814a80af01041bc80530262005409682df151604a2029c04905f202a40338091133e0cd402082d310423c9c5e640498092014c46c815a80a7014c0c280310796010401e83790c5e0a541118aab0c520e7c58187830c96188c07e82ed194a015424d86950ac60e5c09b40558ee601ba029c0490082101c02b8053070a1b7a029c3d100920104203805706f22aac237829518d60fa401e80bd022a014c3228bbd08b603e403684770f19014e05e80490082101c02b837915560a54317801700b6191c5de807d01f201b423b837d00a6213c1ff8093045201543db88a702d5024e14a862f06f20fa4110918d0602146424d405386f200bc11182950c5e010400b87b30f763cdc02a83df0452014c11082e305d20e4c1dd825c80db010403e819680b701047858ff7048a375202bc04102b627ec36740498082019c00f831d030a0054115840700b61b7c024807320423f043db884b09b6015402b828501f2056426b84c11779016e020840700ce0c741158015145640841328fc10f6e3d948628ae48093010400f818500ce0c7411580150106101c0cb829f0192) (q (ReplayFast.packedGroup 6 0x84054800b001a0c7c191832100ee3134054802100160c8c190807708060bc41e7861f009a1424290881304fa3162026c00b01520c8c010832100e2044c05c80ed020e0c7c0268091001a18841e6861f0dd616b43fc813d078600e48e681570295041e00583cb065e0cc43838a0081db0f3c310861f01da050437885e10a423f5466d40ed865e0cc427140b9879e049c292830b01720f3c093830b0a4a03b400283cf07960f347818eef1d4e0be461a8211010a389a054c00501520be410840ed8a220be448d40b985fe146448d40a9879e02a4093830b0a4a024417c891b0a3200141e783cb079a14447138f030ef63bba054c00b02aa04bc0548091020e03b40e480bb024e0c14083800d0042053a054c12f02aa049c005800d004202a405c810701da0724182814f82b205442e140b9825e049c00680b9060a06ac38540b9815204bc0aa83cf0c42187c0108c2b029e02e4630415982b206cc6c94159879e18841e6861f02b102e61e7800d0c420f3430f81b1032606541b080b90b6605662c889570bae1bd20a7c3cf0c42187c61580a9025e055400683cd068e066a097c155025e0244026814e825f0f3c00586210c3e041c60680ed025e0e642f1414f82aa0f3430f814f0071055e0ad8158829f00140ad83cd079e05bc1e5814f02ae0be448e4155804205a4026815504ae14020b4c02103ca09dc172826082ab055413b850082ab0f3430f803902b60984341836306be02e4058844b02a9056e1e783cb079a020c7c4415581220f341e7816f0c3e055401c4159800a0f3c1e583cd02af30d48d54155879e00341e583cd027a051416284d7029646ac00e8fa282a306c43a785d0829f098c8bd825f070e1c020a5c917122607a448a40ff800a03fa0a3c44f1d990506191832109c504de083800b06be04cc49c8cbb012904ce194832709c504be005812e8263001486d412f871e0e44076412d800a02141dc4129880a3ae2093c61b0c3e0adc1bc4123874a3b0c7da8eca822b0d541554037822a00fc31380370c5204a409180050c2a3f0409387291a1104a61f4822704e62d0a093c0050c2a212c0934115807e27840918005007e189c01b86290c2a212c0938e15022a3422093c0d9080a4302091c005007e18a47118d0d1c1e0364731844f09fa386208cc005025d04560028224821f00144ae410386e630143774101800a35c207dc0051f8903de00288be80cb03946ff8e0501ee380403282a91c0503e60048a2e81cb001401880c90c4a019416c8e02819303dc01b80c901c903de00280650f9e380a064ce0101ee382c07c80c91bbd03e600280651196380a064c00500ca380c01380c90c320b62064c00500ca0024701856701923d8447286971c0a170439f87951aea40f419a8819093a1d742298af50bc503de00280c900ca380c7b08f870d2e3804004841f0512142445181571bbd03ae0f78f5d000a225a072cd07000a01942ac8e02819300140328e031c12143c60e86f90c2a3d847e08f8d119a41c40648e01028e3e7c577840b0812157c26f8b488193001403280c91c05037e002817c81af001430a40d1800a0bf445f90391ec103263598e08817f240401f40b5806648ac27b81af17b9028e0028c128133007402040378132001401b86290146389405a8bfb156a38c205ad09b006d028e01b80a306f2007c70340a3800a1cdc01bce13006e389404ec005180100de01b8099807e381c047c0050d7500de00283cf1c26019c703840517f638c4318808f01b2006c01b82b721d635fa047c0671c0e18c4348871500b50196002808f0132382430a8fc100ca162c4508fb080cb001404c8e0900ca382c3d788291bbe0cfc66a408f813238240478005013a377c0908e010132019434680a3128e0b1c17085090122175c8d986d11a0e35d401181ab1ea1028e3468697013a377c0908dff0ab613d46c781412252341c048850912d9027670080651c16028c04e8e0681470cfc2b687951c0902760328e0b0ada021c5f084eb1bfd026608f80990076019404e8dff01f618e204ec00501322f9c68340999c0a02646ff809d01221a4403280a3058e381a051c00500ca382c39f8c891ec2112c22d844f11ca35d470082752175027604c8dff003a1a4402d4099800a009c1f08e0700ca382c3488e050e7e2ad430b861511363f047e682af09ee431c70084d10aaa14242e787211aea1d745d483ff08ee100c4ac91c080cb026403286930c5e1c5401f805b02aa036204cc065007e150c31482f5013215547088e0d007e173c5558d768133001401f85430c521a4c3178fab1c261c542698bb31c2a14249288b7505e243a46844093800a48fa032c11f00ca013434990cb012637fc27b90c700622f4c2bf851b0546025a049c04d01260c247004093800a013434982871c0901960268e0900ca023e0368e0680cb01340328e7b028244a46c78e051aea02442848d07011709a40624065809a1a4c6ff80650022151400b86271a0e110c176817e80cb0194349842e80db00141094065809a0c244a1405b800a339a026c06701520242024c24312e901063f98005809201341db800500820de4051804c800b01041bc8049079a016c0358f6b00820de402d806b0c2e013403d8241076a001414a805322ed016e0208379009a013e3c1807a80830104024803d1fa2) (ReplayFast.packedGroup 6 0x3124028405b8152047c002805b1d7a034474383cd01de3b6c6c286911c9e10146758c890c2a1ebc6a083db167a0f640a040ef800a3b540778edd0c2a3f047d8855708ee292c72740ef81a23a1c04e80631d9d0346054800501a2061c75e801d01de17b46a040ef81a2061c75e801d05ea3b7408f806900ca121c7278b7706ba3b6a068c09d1d9e08c402d80d11c9e0f0403a40d1800a36b404e8ecf00b6136475e40a99d9e027600287ce80e300143594043800a010a02dc031023e29e441d818709ee26bc02d81d708be2a5c3fa8c9a80b720ec025c0ef0889011e04e8ec3024602747618071013a3b0c0258047024202a402d8da68153001404e8ec3080a02a476389df247e3b242848549026502a608781108097012c76381151d6e051c0258ec7066e0274761807102ce001400d82028097001404e8ec301a23adc0258697023e02a474087af0fde2e5c91f8da70a1213542aa806900ca425c19a90cc81a304dc04ec09d1d6e034408a8ec681a3001430a8f8d0f5e20a404e8eb7029618a474087fd1eae34ec19a80d10256369c13081c704c5052e002809d1d6e052c74087fd0a7e34ea0a5c005013a3adc01982d8828f043c740407180e23ada093c00505b1045603881271d8503460878eb700e23b0c004811501a21c52095c0190796417c333806480b7006c02d41238d1a1a4c0998ec681a3048c0f3812b01a1048e74081231d9204ae34480051d8e144430c87550e1e3ada091c51105fa048c763868b1d96001436c4123800a0a9a068c0051d92144430c8e81005e0344763875502550346740802f05fa14443458ecb0c66011c08e80d0821f0524087809d1d85043e054804b003a1a3440580652472011c090805a81533b1c00e808d85be00143f8404b811a012c761408d800a34ec2038017190631fc091907b0f5e18540218d7109ae201c7e085a5092a0ffc28485cd0a5a21b443381471d8e0b7c7ce8bd31d9602a40d3808d021d051e0028d3b080e18547e0908f07fd048e0028d3b002e3a040a581471d963b1c346862719d61ebc0908829008e080c8be8b511b4d043e0878d3a809734ec091804b1d8d052e0a58ec7028e3b0c0028d3b080e052c763801719c1052e0918ec31a76001434580b919d5052600287ae828f04cc00280b90d2633ac69d4141a4720192099c1331d9504de761807180e23b12099c0a91d8904be032807d0081048e0918ec5000a3a0469d82251d9228442248eb682571b5c75b4127800a094c2248403107a3b22091cd3b204a0afc0028ec51b4e04ac75b411581ae011c7618f8d022a0fe476541159d86011c01183cb1e6201948318f8d0fae3f0408a8e810032369c0768d27038a416c0ae8ec909ae0bc41408832822b008c0bb86290e860f5c58183fb1d9104468128e80820700145b640b9823e049476140a9800a1a5c0388eb70c2a212c08180a90172135c74090c31dee34ec8ce800500e23adc30a884b2186112c1e780290a16011c82c81ab09820164059410380e2101475b40b9800a01c475b8f61112a18544258fc51e5a047c39f84050f02369c05484d7017232647648691145102e6002802f1f8a223416a869d0c8208a48b140a9800a01c475b8f6111ca225408f873f0d2e1a8437c923f1d92142434884d109aa13b42aa862d0d320c92038c00500e23b2c1e780a91d921a4405c8e810a623f9c0c1806b1d8e1ff43f8873f14d63d6c5fb90bf1a76004400c8047066a1bdc1788f311b4e098c081849c817302a47de8ec8815302e47408629015102e60028531123102a6038803301523b1c34684f5178a0dac28c86fe815301c476584f7000a18547e0873f006640bc1fb8403089605cc132820505aa0ffc35190be80e301c40548bc1000a000401686930e2612e403586291d02005469d806909ee431c3d6806510d2048c2aa857f037a149c30a899b0fda3dfa054cbc1000a18a474085310fe101c66d380710272011c03bc07f008101c600c90911d0101a6005903280430084005800e809b06648ad81928073051c761400b8c363214034815d009a00e4034800b004201c403b83cf07961fe426082e70a8e16c42834071807202a4034404d809a00e403483cf001a0f2c0ae87f9098206ac17389f70bee17e4283404d80d20ef41d683cb079a267c14d813708f100e603483b5075a01c402683cf024e0f3430f803902de429c1a6899f00ca073444240698b520f3c093804d022201c41e690a702de187c01c8021011200f405c827722f632dc130838901220d8c1af892d0162241448b814b0b5e12d4034892511fe14ec18a81148173002c28080b9121e1f1409381bd00c9044612b85a90a020efa083c095022209c456540ed8c6a16a442e40718c6a01c42d4815d10b901c631a80ed10ba002c010811103b601c2076c04d079e049c0768065012218841e6861f00420eb40978133007206f40a085090a4a041c3b486ed05e20c8418f871d120e07ac4844141879e0ad4627890c826703b42c3412f8c4207341b981d3069623ca076c04d079e049c09783ad026605040768525189e246c0ae83e711fa05248fa890d0ff20742097c16918b6083205cd17b04c60e2c04a40a9864e1fe2026c005004202a405c810701da0ef41e7800b0c420f3430f804d0de217845fa8a09092641340b1823504523f1c13e8a4e809b)))) (q (q (ReplayFast.packedGroup 6 0x2c4022804d013600fc08e80290356046c0ca85910bb2176c079810922d502c601f804d023a01143c2809b00b209645f4409b823a01143c280bb0696039c24e4045807e01340d58029008a13043fc809b0b0e02ec31a834b03ca206424e82e70af6038428380b30c1211aa04dc045098200fc0d58029023a02c404d80dd0b7216c4059839d0366065412c80e3015602fa06ec03f038200fc02284c10162026c1a383430052047455281ad0ff201340d5827104b2025419582e70a0e18242fc899b1a3a11ac0ca80b301b6038c82a861f0c42220c33d40b181620114260803f009a06ac014811d13f209fc0db40b1808a1fe4260803f009a06ac08e800b00d2303c12b8059068e02c40dc850705ce041a058c5f70b6227da022c03f009a0474022800b00d2303c010815d0b0e095c0df8058808b00fc02681ab00520474022858704fe27dc2c88d1d13f2330a055cbbb192a26f204dc04d103212742d88da0808b49bc08e804504e200fc02681ab005202ac68e809b198502ae08e804504e209dc0d58029103206541a38259039602541948161216a02ac059810b01c62eec05f40ab894a325405f409b8b6216442fd85dd0bb2176c8c9849c808b00fc0d58029023a0e740d8846b0c0216e4661403f83560474022803f103206547f0838b22b900fe0228585007e063c4a28262807f047402291010156097c13a803f0076127408e91750156097c1388335013502ae24e8335023a45d4022825915960e7415d891101371aa416a90ed0291011608e89cd220201340d58029244e288404d8c030156127402280dd208d02ae073912504c501360d58029023a331c026858b090e026e0ca80e91fc101360588819005206ac08e8cc7009a13cc276809b033e02cc05581cb012e12bc07380e9069602fe33c8bc90ced02c604d80ab224a267a055c02903560474663804d09e613b404d819f016602c424e8195164e0964079409b809a13b42798029035604742c680bf0386026c05981b30226025c2c0893d103206541ba85e72325026e02680bf09e613dc0e180ab013611ac2fd81c50b39026e27c84ed0356047424e819506c2160408b82710d5204d404d41c5838a096424e41c5928a17ec23541c3809a13cc27b81c1873a06c423540bf805202fc01d8cc6837f09c430940bf80520f3c08e80bf007e013427684f309ee06ac13f809704ea06c656584b10739013601481bf036201340d584c1128e3cfc170811d0d1a3f0c85a83290bae149c010827104ae0a0c04a41bf835609d4428821b073a45442ba89ca837706ac0148acb0042036c4f98ff1075e120a0a0c9a31d763b0439f8140837318042fc81b78b2227da0d9c1ab005202cc160839c80b306ac014811d103212742ee85910c0216c42d984c10166016466141b1a16a130419483cf20b211ec2b08ffd06be3322010c11d15960164010404d8ac204740d590b507560d7c02641ad83560474385830506460c7c3fc41a7810e40a20d1c4510201001600284268343001429a419b800a091a0ccc00516e9065e0028c6e83270014342418b800a38ea0c2c0050a45060e002856e830300140ee417f800a17f20a9c00502a505f60028b4082f300146444177800a13720b9c005229505b60028cea82d700146904169800a335a0b3c00520b90596002866c82c700143fd413b800a04ea0adc0050f550566002851e815b00140564157800a1b720aac0050f45054600281c0829f00143e4414b800a42b20a3c005116105060028800826f00142cc4133800a3d6a095c0051e81048e002897e824300145cf4115800a3d82088c0051135043e002884481df001433040ed800a10f206fc005087d02a6002872280b70014392405180a2019402d804708fe02140548ebd055a3b52054c00501520144032805b0d0a011a054c00500a2019402d80470152106c76740d18c320cea054c00500a2019402d804708fe02a428f8ebc8153016c02380a901a23b6c0288065079618a4884814d1db90346002805b008e014409d80648153001402d804700a20194054813b1db502a600280d11b5a02a476e80ed075a0144032805b008e099c15a8e4f0a122642068c00501523b74743805b008e01440328085003211fc00181fb10b214f4028806500b6011c4598eda8153016c023805109560192028c00501523af40288dad00b63d3c02340a9933e00140548e4f00b6011c0288dad010203446a08027090201ac40587531d9d03465158361066a02a4727805b008e01446d6808100262cdc52d88271d9e335476d81650c1e0d34314913a8153016c02380a91d9e267c1a587791db902a600280511b5a42bc6a0801300b61dfc023405188da3a1c0288ecf0152267c515833504ca034472790af1a8200546408ca681a311b474380a91456099414d899f00b6011c0b3808701a217246a040d1997a1202054c05b008e3af40548e4f010e267c14d8ed5089e26346a08cbd00d102a676a8ebd00a23b3c09080691a82016c4b0804680a300142368e8700b6011c4cf8a2b066a099476a80511d7a007453790db05aa393c1a590b5042e3b72028c99f066a0a6c25c800900b6011c0288e4f06963b74288905301be21e43ae88290cf60b44248848905aa128485a4051800a267c51583610972002402d804702ce021c2b490b11db605941a683ad071a) (q (ReplayFast.packedGroup 6 0x1840aa8d3c8017027402284bf003200dc34d812e800f001c00540d1800e034207ec00701f9018600380608217001c1754109800e21aa083c00702a503ee003849881f3001c1ca40f7800e32aa074c00702ed034e003816c819b001c24040c9800e182a062c007099d03060038c8e817b001c8de40b9800e172a05ac007167901a600380688147001c82a409f800e3cc204dc00702850266003813e80fb001c0a2400f800e003a022c69b006e0194022809d006e01f40818eb8811b17dc2fd8585213d011604e8037011a004c022821d1c9502360b8826f0c522c0c04e80d3006f0de401b80e9035100de1bc8a61006d022e02b804081070234028407f807e392a03bc01b010a0322038c013008901b656685691a7a004c6d4403f803e36a2012c00700e23b040368047010636c42288081007e01dc745802500fe0f3c090847f0181020e0388ec100da011c07b8065010a11fc1568ed880ef001c0388ec100fe01b4023801d00ee36c407b8065010a11fc3c78f2d1f6205a476f4071800e00fc03f83cf00da011c0458027018100fe0368047007e01fc6a280b91d82046457c8ede807f01fc03680471a8a02e4760808b00ca00c400f81af1b623b6405a8e8b04d201c42388489095e12c401f407f813201fa03bc01900da01da03fcec11da601b4023808300fd024e0c1804680ff36c404080a280e313dc8bc8f4d24560fc428485d71d1643d40628d4480db0274769806d1b62012c76080f90126112c03f84470b16394a025c0070062305441d8a9709ee29e42be89af0fea2b64025406d80da3b0403881971a8901b603681871da501c6003806900ca026c038409980da3b4a038c007017a027c0388ec100da115c769407180e20d747698083803e0332038cedf1f6211dc8518ec100e23b4c0498a4b0106394a049c0991d16024c066801f1b6203e422d8ed881f3006c07c83dd080e351402083cd00fe01f4729905f00c903e642580d681ef001c03480b91a8903360ba8e5281470f44066804081273b4c0498e53014632146d8876701ad024e6c28edf0a32024a06ec01f01b9036606c83d481eb008c20840ed849a0de2074c4610055039e5f080f881cb009422140c7884214f2060cf3100c902e600b84070172068c6d840b9817234d476c40b988fe0194515826504ea3a2c76c844f07e9022e04580310309022e042847f0842066c853801f1b62252476c406d80da36c428884b9022a055c7c384770986428c00f90a680db01b47458ed909f60274023406d80da3514013806a80db01b4745851101163b62036c03300d718a4093404f830600440c540078446023c003804f0a22058c0ab85550ad211dc7f08046809f001c092865f02fa001e08f8006801b16ec0274007811e088c0358637000e3ae400684bf1d9a32146d4807f08b63efa006c223000e3ae431b800d010e020c05c855300c90036111800701323ae2003c2230c6e0474035800d000e12fc0a480d700da36a40638047010e064c5c680e5018234f2036c019146d001e11180e7008e001c766806b160600343ac805100da3b448848c8514b23b4c3028da881cf088c31b804500d62c0c06381711b5209bc00980d381a634f2071c14f16ce03da070c42b01ad001606b80051f750366139825a806f00dc1bc4067803e3692031c06502763afc23f8057010a1084357815b0a7a3b0202bc01f0a6d014e287814f190a013e6488eba806f015c027802b80ce018c033805700ce028c06b814900f609040298829137e00ac1078036805720a43148fbb0792083c015916280a7019c03d801104820ed4035861722ee2aac14a805280c7018c02b40a380ce278406c80a280cf039c07180670c4e014420280d710960f6c27081a101c203743c08da881cf038c0358619080a035c0bc8fc120460f6a071c62900ce3aec723862700a2186408a88e501c6018c760833f1392155406e844724662f1c23a40e38c52019c07140e180ce0bd431480e101c7027475c40e181c2000405140e180ce18a4313805105ea03840b9804081c304a44ef81590e7a3b4202fc261005e0ed44ea8b0306c607fc035825503ae017c09e40dd81ea09d434140db808212a40d384a7008d03262288f47015902fe0c980648177019c01981271a7902ce0c0806481632f8406480b100d6064a058c69317c2054c064409b9e5a03ea03bc04700b30204020404d93760192022d15100ee36a201fc29b017e03ca010c0090ced002e00590aa803f01340d5811d007e011404d80210a06016424e819506960d1c2c885fb016601140108505009a016424e834b035604740ca8555066a135c014809b003e00fc1bc8091008e039402880850162112c076885b10be222c16f88230d4a3b3439f8ed2816306ac08e8059032a00fc02280210a06013424e834b0b22176c2ec85fb0162463a059c8510c521ea41eb910e80b3026c01f804d023a01143c2858700b2455c2f385fb06e6013400491c08163026c022804d007e04743c2858700b209c48c94021823a01143c284c1216a0ca4010893f0376195449782770ac1008626090b50652026c24e8343068e02540d9827115960084266409b808a00fc02681ab00520474034809b016606540588d1d0a06330a059c03f009a04740228785013601641a18655005206ac08d81cb01b6128442885608163) (ReplayFast.packedGroup 6 0x3ae40058039008e217c44780ad00ca0a6c515826504ea3b340778da90f8219f423b8020801f008c0098629190a36a40078e4b002e01c469e40178c520f2c019800b008e027c05f400f8046004c3148c851b520f2c019800b008e003c0c68265002e009493780b2802f3b342f48050802700dc016800b008e005c00981a708da230a00bc00b008e38dc2b4851102c5004e01b80510026005c0148c85008a391c6c3801b00750116642800b008e01142dd8146808b321475d8da500160fbc02340298016011c30d80430ad204c475d8d390de600a2021c0cf1c8d005e009803700a2002c0238017008a391a00bc03d0016011c2b48183162e005c13a8ebb14561bcc032403b81b6391a009c0370016011c1e58629006600ec021801302ca39340bd89c11ca2442401240438c5232140058043008d00ee3148c85006e002c023803b0087013c6c3403b879600cc31480370016011c01d81651c9a346422a809f009900ee3148c85006e008c0058047007601940668d3f00da11542888150807700cc314800b0302011a01bc0370096004c01d83cb005a010c019800f0c52008c0058047031a09cc1dd80590186019466280ba80b3469469f404b80760f2c0168037008600cc314800b008e0204025806508fe1e4c357817b10be009415091091dad012e0058047010249bc2d580248087002c0238081012233149378d29004a004c2d5403b8016011c01b8081011600dc005804701020224081800b008e3aec648804102422c5c23f819d00c900de0168051008600dc033801f1b2e00cc01d40378016011c18c803721b21f2c012404380a2002c023804300ce011627080d71096052c16d81588087004401dc03b008614440cc403b805a33140358090805b002c02381e7005a005400c803b00ae010c66280650a2205fa021c01f19e500ee0f3800b00e6002c023802d000201442b4812b0016011c23f8065133e0cd40994031830601ca016c00b0746011a015c0e100c9008e015802d00620144021802300ca28ac75d804500960092011c023001600ec023404b8016011c13282750bd23692022c149008600b4011803d0056002c02386930272041c7238065010e28ac0018275162d010e0188051005a00ac00580471cfe010c0328107033605fc34985550a1200948a182df09ae069475d404380620144016802b029220a473f88db133d00c60168023007a00ac00580470062185c3138ebb083239fc53b825117fa1034021826503de26cc3ff847708fe2234032863f053629fa021c00b008e28ac56480651816048c427865b1fb900c60168023007a00ac0058047006239fc53b8bfd01d609945158065007711fc0aa4031804600ac016803d0016011c6428da5162e0162016c023007a002c023803b00621a4c0168bbf176a010c244849117c5010e3498bbf09de0a6c5158201133e0d845f083cf00861db45d3800f01e200cc052404395861cca016c29b1456267c2aa872f0afe011428484c503be0424043804b08ee19ec021802d0c2e0784053843a8097100479c80de805b0a6c515899f0cf2010c161802d01550116349896e8063002c023802300760a6c4cf803d01ae3f0427b8031008a187430c8691205e100c1fe83ff08ee142433d83512299011601884f7218e1b5443481890659010e33c8357224a03ca01dc04300c9008e015800b008e00ec022804b007601940058047004600ec032800b008e00ac23f80d101ae183c7e08fb11d7d012e0328027030901160328d39008702c401280d1032500ee01583cf145600ec13a80b5016e34e201dc99f066a00ac4058d391a522f8409980508057002c023802b00ca267c515833504ca00ec20380170222052402180d30202059c7e6880708461a4c346803703e60094028869f015100ee0158065101628ac1e880451a5209d458b803a808b007401dc02b0016011c4ec8512806f002c023844f0b7609d4742402b801604b40234029816a0192011c0250d26041a005c037001600a402580231fa20194022858b162e035c0a4802b247200ea022c447001600a4025923308ea08c430080748077327468c402ba472391a011c0370052002c4058045095200ec011804b05ea00941189161089601d42429233095e155402f860f0c5a419401586770eba14dc0488ca10a02275402d826104ca20e403e84d709f2014416f814080b70cd402d8fbb11cd017e0058029007608c48b0807524661554225880b008a008c025803705ea0094030805100f2097c1308683051627541b1805f00fa024426b84c9026e3aea03cc037001600a4025803b00c2014417a823122c201d4919855508960114012826501ae13240658ebb0ece36aa03ac311012e149c06240459016012c04680748077202c02585f900ea03d2014c00b05ea00dc00f802901ba00ec40580450146027427c894700c2042c06080990a821a0c13891cd049e01e204ec0a300160bd4014803b1016007c04e84ed0132026c1b48683239a02bc222878708ee01e4201906b01ad027604e800a8147002c01d815f013b08c4166916080c303ec4218946808b0d74005403b9fa2002c01b803b0e8d002e04e8037001636a400f8e4b008a3ae40518c8500c1028e04e80371c9600ac030c4bf003a1a6c03292391601011604e8037001636a41e680a32146119423b8447090a))) (q (q (ReplayFast.packedGroup 5 0xeb415c806e800b00bc06c825f03fa03f2001c3790003002c023800300120004040808500ca01a406680051b49002600180230016011c006847708fe019401a829b1456002433b80f1058612dc820400d8006003c0068625004e039c00d8024801b004400680570026003c00580470d5e056c01285550d1649bc1a5873b06e61fda001c011001a004c007800b008e005c0328091010a11fc00c801d002a000c2cd401d9a8603fc1e28d3901ce009200cc0130022002c023801700ca11fc042800f089229dc357815b018e0092001c06508fe0214048801500061abc0ad884d004a12ec073828500c5005e00680130046002c023800924de267c14d8025066a159c2888adf021d004600b8011001e189c006800b008e321400c8065056611fc1dd80e5162e0074010800b008e11fc00680231a7203a40b5834b052d008600580470022005c0078627190a0064032847f001a0acc1dd80e500ee007658b8da512ce33ca00cc00f0c4e321400b8011001a004c005804724de0a6c01280d90ace039458b864e802f00440078627001a002c0238081010a0194642829b01b203946d28dab12c233ca008c759001d00360098011001e0034012800b008e039c02140118022003c00b87590016011c009800f002e189c0068025190a2c5c02e8020802f004c005804700e60084007800d004a039c00b8a7700d214da008c00b0125003600c800f00221d6400780110c4e3214011800100161c4c0b780470026159c00e8ac70d123f9c237800d124d007607f80531c8d006e009800b008e0f2c01540118022006c009800f0016011c039801d005214dc1e586250057027c0a680648053004c005804700d200865228064803b004453b86250892350c28780e28037002c02380130ace003c01e8019002a006c53b807308920cfc7c98e888037003c8128759162d0066007800b008e010404381a7204a01ca00bc00b0062011a009c00f0046004c00b8019204a36a200cc01b0eb23ae200bc0130046003c0058047097e007400a801900123ae469e8da9007e28bc22480691c9600947688a3f00c9004e011800b008e0104040808700fd003e00780110041003e0098023002e3ae41e5800f097e321c645800b008e00a40008015003234f401f80c91c96019476681bd08fe04440bf819b02423f8c28685170b3e11340c8810501a900a600580470056004c01180171d72033469e80130046003c25f800b008e035c0a488931c96028401f40218026008c0078083097d005e0098023001e12fc00e800b008e005c01f8e4b010e26c200bc0130046003c25f800b008e020407c8ecc801f04440098023001e) (ReplayFast.packedGroup 3 0xc01783e90c32003c139830117320c3c04d400f800600040ff8241137100360008003000a00bc00683b504821e0c05e8617001d00360028003005e000400686171606012407e400d800600045d180010006001401780b901fa0d8c076400b907e03da002c0090002000c1f482e305d20254148862f00aa0e8480a800b000a188a005c00305da0b8c000807b0d290026000800307d200240868003005e0004004839f0c2e002c006807b076a090405e800f86464502006c00b000200241b2400b80060004004839f0c32185c1f4813911f601bc14a8095047e098c4e9822106a244645da400980020a4412f80030002)) (q (ReplayFast.packedGroup 2 0x41f48005000e09d400f800b13e606d400482e300f61a0a004c00304ea00040ff9107047d00160008003005e00340028627161623e2002c001000600345308009000a00340088003000200bc0078273052a0eec0379167075a1ddc2f285fb1775004600180130c520042009c00114c2000a008c0010c62) (ReplayFast.packedGroup 0 0x478003005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44126 : (runProg 6 (evenMask 217) (s44126,get4 s44126 0) p44126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h25 h35 h50 h51 h52 h57 h69 h74 h75 h85 h89 h99 h116 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s44126 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z932 u81 81),Z5072,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z6064,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2477 112),Z7099,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5256,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u35 Z1995 35),Z6418,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u52 Z2853 52),Z7493,(R u52 Z2853 52),(R u52 Z2853 52)⟩⟩,⟨⟨Z377,Z4124,Z377,Z377⟩,⟨Z1395,Z5479,Z1395,Z1395⟩,⟨Z2179,Z6730,Z2179,Z2179⟩,⟨(R u52 Z3066 52),Z7800,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R Z643 u9 9),Z4870,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1580 32),Z5749,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z6899,Z2334,Z2334⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u81 81),Z5138,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R u113 Z2518 113),Z7151,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3774,Z270,Z270⟩,⟨(R u119 Z1193 119),Z5277,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2050 48),Z6538,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7545,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4556,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1444 96),Z5603,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6788 u118 118),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R Z3126 u57 57),(R Z7848 u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z680,Z4923,Z680,Z680⟩,⟨(R u32 Z1629 32),Z5813,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z6957,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3328⟩⟩,⟨⟨⟨Z153,Z3619,Z153,Z153⟩,⟨Z1017,Z5183,Z1017,Z1017⟩,⟨Z1899,Z6295,Z1899,Z1899⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7408,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z303,Z3832,Z303,Z303⟩,⟨(R u96 Z1241 96),Z5308,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6618,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2995,Z7596,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z508 74),Z4757,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1490 u21 21),Z5679,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),Z6815,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3164⟩,⟨⟨(R u11 Z737 11),Z4992,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1654 96),Z5869,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),(R Z7011 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3385⟩⟩,⟨⟨⟨Z176,Z3666,Z176,Z176⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5226,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1954,Z6351,Z1954,Z1954⟩,⟨(R Z2757 u50 50),Z7461,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R Z1333 u10 10),Z5389,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2144,(R Z6684 u118 118),Z2144,Z2144⟩,⟨Z3037,Z7741,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z607 74),Z4789,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1547 96),Z5712,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z6867,Z2308,Z2308⟩,(R Z3233 u55 55)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5056,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5998,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7072,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z5104,Z941,Z941⟩,⟨(R u52 (R u35 Z1824 35) 52),(R Z6082 u118 118),(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨(R u112 Z2481 112),Z7105,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u85 Z1177 85),Z5261,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u119 Z2013 119),Z6422,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2921 113),Z7499,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z382,Z4204,Z382,Z382⟩,⟨(R (R Z1409 u75 75) u89 89),Z5507,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2189,Z6738,Z2189,Z2189⟩,⟨Z3094,(R Z7810 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z654,Z4878,Z654,Z654⟩,⟨(R u96 Z1600 96),Z5760,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,Z6936,Z2338,Z2338⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3561,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z989,Z5144,Z989,Z989⟩,⟨Z1879,Z6132,Z1879,Z1879⟩,⟨(R u113 Z2558 113),Z7157,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z288,Z3800,Z288,Z288⟩,⟨(R u32 Z1210 32),Z5287,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),(R Z6550 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,Z7551,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z491 74),Z4620,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1451 96),Z5630,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2241 u75 75) u99 99),Z6793,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3135⟩,⟨⟨(R Z697 u10 10),Z4929,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1642 32),Z5832,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z6964,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3335⟩⟩,⟨⟨⟨Z158,Z3637,Z158,Z158⟩,⟨Z1027,Z5189,Z1027,Z1027⟩,⟨(R (R Z1923 u69 69) u117 117),Z6310,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2705 u21 21) u55 55),Z7415,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩⟩,⟨⟨Z310,Z3852,Z310,Z310⟩,⟨(R u96 Z1247 96),Z5317,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2121,Z6626,Z2121,Z2121⟩,⟨Z2999,Z7610,Z2999,Z2999⟩⟩,⟨⟨(R u11 Z518 11),Z4763,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u85 Z1507 85),Z5693,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2280 112),Z6841,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3180⟩,⟨⟨Z764,Z5003,Z764,Z764⟩,⟨(R u96 Z1658 96),Z5883,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),(R Z7017 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3394⟩⟩,⟨⟨⟨Z184,Z3680,Z184,Z184⟩,⟨Z1114,Z5231,Z1114,Z1114⟩,⟨Z1963,Z6369,Z1963,Z1963⟩,⟨(R u119 Z2823 119),Z7467,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z344,Z3874,Z344,Z344⟩,⟨(R u74 Z1350 74),Z5395,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2164,Z6710,Z2164,Z2164⟩,⟨Z3045,Z7747,Z3045,Z3045⟩⟩,⟨⟨Z620,Z4817,Z620,Z620⟩,⟨(R u96 Z1557 96),Z5720,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R Z6877 u118 118),Z2313,Z2313⟩,(R u119 Z3248 119)⟩,⟨⟨Z894,Z5060,Z894,Z894⟩,⟨Z1753,(R Z6012 u118 118),Z1753,Z1753⟩,⟨(R u112 Z2437 112),Z7079,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5122,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1857,Z6094,Z1857,Z1857⟩,⟨(R u112 Z2485 112),(R Z7132 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z260,Z3762,Z260,Z260⟩,⟨(R u85 Z1185 85),Z5265,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2023 119),(R Z6432 u118 118),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2933 113),(R Z7526 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z391,Z4240,Z391,Z391⟩,⟨(R u32 Z1419 32),Z5540,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u35 (R u11 Z2204 11) 35),Z6745,(R u35 (R u11 Z2204 11) 35),(R u35 (R u11 Z2204 11) 35)⟩,⟨(R Z3104 u116 116),Z7817,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z663,Z4904,Z663,Z663⟩,⟨(R u96 Z1604 96),Z5784,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,Z3320⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3595,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u52 Z998 52),Z5152,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1886,(R Z6150 u118 118),Z1886,Z1886⟩,⟨(R u113 Z2616 113),Z7170,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3813,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1218 32),Z5298,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z6561,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2986,Z7564,Z2986,Z2986⟩⟩,⟨⟨(R u74 Z498 74),Z4732,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1458 96),Z5657,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R Z6801 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3150⟩,⟨⟨Z705,Z4934,Z705,Z705⟩,⟨(R u96 Z1646 96),Z5852,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z6970,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3341⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3644,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1038 u116 116),Z5202,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1931,Z6324,Z1931,Z1931⟩,⟨Z2742,Z7421,Z2742,Z2742⟩⟩,⟨⟨Z320,Z3857,Z320,Z320⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5360,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2133,Z6642,Z2133,Z2133⟩,⟨Z3018,Z7616,Z3018,Z3018⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4774,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u32 Z1522 32),Z5697,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6847,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3190⟩,⟨⟨(R Z773 u75 75),Z5023,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨(R u48 Z2408 48),(R Z7028 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3424⟩⟩,⟨⟨⟨Z188,Z3699,Z188,Z188⟩,⟨(R u85 Z1124 85),Z5247,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1974 u118 118),Z6374,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 Z2833 119),Z7473,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z349 u69 69),Z3879,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1360,Z5415,Z1360,Z1360⟩,⟨Z2168,Z6717,Z2168,Z2168⟩,⟨Z3049,Z7753,Z3049,Z3049⟩⟩,⟨⟨Z627,Z4840,Z627,Z627⟩,⟨(R u96 Z1561 96),Z5733,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z6886,Z2326,Z2326⟩,(R u119 Z3254 119)⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5064,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1760,Z6026,Z1760,Z1760⟩,⟨(R u48 Z2462 48),Z7085,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,Z5129,Z972,Z972⟩,⟨(R (R Z1867 u99 99) u116 116),Z6114,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u113 Z2508 113),Z7145,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z265,Z3767,Z265,Z265⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5272,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2039 48),Z6444,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,Z7539,Z2958,Z2958⟩⟩,⟨⟨Z404,Z4480,Z404,Z404⟩,⟨(R u32 Z1430 32),Z5561,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u35 (R u11 Z2209 11) 35),Z6780,(R u35 (R u11 Z2209 11) 35),(R u35 (R u11 Z2209 11) 35)⟩,⟨Z3115,Z7830,Z3115,Z3115⟩⟩,⟨⟨(R Z669 u69 69),Z4912,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1608 96),Z5790,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2346,Z6949,Z2346,Z2346⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u52 Z1008 52),Z5164,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1893 u33 33),Z6164,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u52 Z2648 52),Z7401,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1232 96),Z5304,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z6601,Z2083,Z2083⟩,⟨Z2990,Z7590,Z2990,Z2990⟩⟩,⟨⟨(R u74 Z503 74),Z4742,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1476,Z5668,Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z6808,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3156 u117 117)⟩,⟨⟨Z721,Z4943,Z721,Z721⟩,⟨(R u96 Z1650 96),Z5862,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z6998,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3359⟩⟩,⟨⟨⟨Z172,Z3651,Z172,Z172⟩,⟨(R u85 Z1070 85),Z5216,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1937,Z6342,Z1937,Z1937⟩,⟨Z2749,(R Z7448 u118 118),Z2749,Z2749⟩⟩,⟨⟨(R Z326 u3 3),Z3862,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u25 Z1311 25),Z5369,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨Z2138,Z6648,Z2138,Z2138⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7626 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4779,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5704,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2302,Z6861,Z2302,Z2302⟩,(R Z3208 u118 118)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5030,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1730,Z5974,Z1730,Z1730⟩,⟨(R u112 Z2429 112),Z7035,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3430⟩⟩,⟨⟨⟨Z192,Z3706,Z192,Z192⟩,⟨Z1138,Z5252,Z1138,Z1138⟩,⟨(R u35 Z1978 35),Z6398,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7486,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨(R u25 (R u11 Z1374 11) 25),Z5453,(R u25 (R u11 Z1374 11) 25),(R u25 (R u11 Z1374 11) 25)⟩,⟨(R u74 Z2172 74),Z6724,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u52 Z3054 52),Z7766,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z634,Z4850,Z634,Z634⟩,⟨(R u32 Z1576 32),Z5744,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2330,Z6893,Z2330,Z2330⟩,Z3264⟩,⟨⟨Z923,Z5068,Z923,Z923⟩,⟨(R u35 Z1770 35),Z6046,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2473 112),Z7092,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3493,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z933 u81 81),Z5078,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z7100,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3735,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5258,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2001 u55 55),Z6419,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2864 u55 55),Z7494,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z378,Z4148,Z378,Z378⟩,⟨Z1404,Z5480,Z1404,Z1404⟩,⟨(R u74 Z2180 74),Z6733,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3075,Z7801,Z3075,Z3075⟩⟩,⟨⟨(R Z644 u9 9),Z4871,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1581 32),Z5750,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z6900,Z2335,Z2335⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3557,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z985 u81 81),Z5140,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1873,Z6129,Z1873,Z1873⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7153 u118 118),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z272,Z3793,Z272,Z272⟩,⟨(R u32 Z1203 32),Z5279,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2053,Z6539,Z2053,Z2053⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7547 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4564,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1445 96),Z5606,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2238 u75 75),Z6790,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3130 u57 57),Z7852,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z693 u10 10),Z4926,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1631 32),Z5814,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2352 48),Z6958,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3331⟩⟩,⟨⟨⟨Z154,Z3620,Z154,Z154⟩,⟨Z1018,Z5184,Z1018,Z1018⟩,⟨(R Z1919 u69 69),Z6297,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u49 Z2686 49),Z7409,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z304,Z3842,Z304,Z304⟩,⟨(R u96 Z1242 96),Z5309,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6620,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2996,Z7605,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z509 74),Z4758,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 Z1500 85),Z5681,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2274 112),Z6816,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3165⟩,⟨⟨Z739,Z4993,Z739,Z739⟩,⟨(R u96 Z1655 96),Z5870,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z7013,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3388⟩⟩,⟨⟨⟨Z177,Z3668,Z177,Z177⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5227,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1955,Z6361,Z1955,Z1955⟩,⟨(R Z2759 u50 50),(R Z7463 u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z335,Z3869,Z335,Z335⟩,⟨(R u74 Z1347 74),Z5391,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2158 u10 10),(R Z6686 u118 118),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3038,(R Z7743 u118 118),Z3038,Z3038⟩⟩,⟨⟨Z611,Z4793,Z611,Z611⟩,⟨(R u96 Z1548 96),Z5713,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z6868,Z2310,Z2310⟩,Z3234⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5057,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z6002,Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z7074,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5105,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u52 (R u35 Z1826 35) 52),(R Z6084 u118 118),(R u52 (R u35 Z1826 35) 52),(R u52 (R u35 Z1826 35) 52)⟩,⟨(R u112 Z2482 112),Z7106,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z249,Z3759,Z249,Z249⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5262,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2017 119),Z6423,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2924 113),Z7500,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z383,Z4212,Z383,Z383⟩,⟨(R (R Z1410 u75 75) u89 89),Z5508,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u35 Z2191 35),Z6740,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R Z3099 u116 116),(R Z7811 u118 118),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z656,Z4889,Z656,Z656⟩,⟨(R u96 Z1601 96),Z5764,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,Z6938,Z2339,Z2339⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z5145,Z992,Z992⟩,⟨Z1880,Z6138,Z1880,Z1880⟩,⟨(R (R Z2574 u116 116) u118 118),(R Z7164 u118 118),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨Z289,Z3801,Z289,Z289⟩,⟨(R u32 Z1212 32),Z5288,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),(R Z6552 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2983,(R Z7558 u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u74 Z492 74),Z4692,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1452 96),Z5645,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6796,Z2242,Z2242⟩,Z3143⟩,⟨⟨(R u74 Z702 74),Z4931,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1643 96),Z5834,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),(R Z6966 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3336⟩⟩,⟨⟨⟨Z159,Z3639,Z159,Z159⟩,⟨Z1029,Z5192,Z1029,Z1029⟩,⟨Z1924,Z6317,Z1924,Z1924⟩,⟨Z2736,Z7416,Z2736,Z2736⟩⟩,⟨⟨Z314,Z3854,Z314,Z314⟩,⟨(R u25 Z1255 25),Z5353,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2122,(R Z6634 u118 118),Z2122,Z2122⟩,⟨Z3005,Z7611,Z3005,Z3005⟩⟩,⟨⟨(R u11 Z519 11),Z4769,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u85 Z1512 85),Z5694,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),(R Z6843 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3181⟩,⟨⟨Z765,Z5007,Z765,Z765⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5895,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),Z7019,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3395⟩⟩,⟨⟨⟨Z185,Z3683,Z185,Z185⟩,⟨(R Z1116 u21 21),Z5232,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1971 u118 118),Z6370,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 Z2830 119),(R Z7469 u118 118),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z346,Z3875,Z346,Z346⟩,⟨(R u74 Z1352 74),Z5410,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2165,Z6712,Z2165,Z2165⟩,⟨Z3046,(R Z7749 u118 118),Z3046,Z3046⟩⟩,⟨⟨Z621,Z4821,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5722,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z6881,Z2314,Z2314⟩,Z3250⟩,⟨⟨Z897,Z5061,Z897,Z897⟩,⟨Z1755,Z6020,Z1755,Z1755⟩,⟨Z2453,Z7080,Z2453,Z2453⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z967,Z5125,Z967,Z967⟩,⟨Z1859,Z6098,Z1859,Z1859⟩,⟨(R u112 Z2487 112),Z7134,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z261,Z3763,Z261,Z261⟩,⟨(R u85 Z1186 85),Z5266,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2025 u99 99),Z6438,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u113 Z2936 113),Z7528,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z392,Z4296,Z392,Z392⟩,⟨(R u32 Z1424 32),Z5541,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u11 Z2205 11),Z6746,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3105,(R Z7824 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u69 69),Z4909,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1605 96),Z5785,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2343,Z6944,Z2343,Z2343⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z999 52),Z5160,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1887,Z6158,Z1887,Z1887⟩,⟨(R u52 Z2645 52),Z7171,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R Z295 u69 69),Z3814,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1219 32),Z5301,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z6563,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2987,Z7565,Z2987,Z2987⟩⟩,⟨⟨(R u74 Z500 74),Z4734,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1463,Z5658,Z1463,Z1463⟩,⟨(R u48 Z2253 48),Z6803,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3152 u117 117)⟩,⟨⟨Z706,Z4935,Z706,Z706⟩,⟨(R u96 Z1647 96),Z5857,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6993,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3351⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3645,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1039 u116 116),Z5203,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1932,(R Z6330 u118 118),Z1932,Z1932⟩,⟨Z2743,Z7422,Z2743,Z2743⟩⟩,⟨⟨(R Z321 u3 3),Z3859,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5362,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2134,Z6643,Z2134,Z2134⟩,⟨(R (R Z3020 u51 51) u57 57),Z7617,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4775,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1523 32),Z5699,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,Z6856,Z2292,Z2292⟩,Z3191⟩,⟨⟨(R Z775 u75 75),Z5024,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1723,Z5956,Z1723,Z1723⟩,⟨(R u48 Z2410 48),(R Z7029 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3425⟩⟩,⟨⟨⟨Z189,Z3701,Z189,Z189⟩,⟨(R u85 Z1126 85),Z5248,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1975 u118 118),(R Z6382 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7480 u118 118),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z350 u69 69),Z3880,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u25 (R u11 Z1363 11) 25),Z5416,(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨(R u74 Z2169 74),Z6718,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3050,(R Z7760 u118 118),Z3050,Z3050⟩⟩,⟨⟨Z628,Z4843,Z628,Z628⟩,⟨(R u32 Z1573 32),Z5738,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6887,Z2327,Z2327⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5065,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨(R u48 Z2466 48),Z7087,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3539,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z5132,Z979,Z979⟩,⟨(R (R Z1868 u99 99) u116 116),Z6116,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u113 Z2509 113),(R Z7147 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3769,Z267,Z267⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5273,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2041 48),Z6446,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,(R Z7541 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z405,Z4492,Z405,Z405⟩,⟨(R u32 Z1431 32),Z5583,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,Z6783,Z2218,Z2218⟩,⟨Z3119,Z7831,Z3119,Z3119⟩⟩,⟨⟨(R Z670 u69 69),Z4915,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1624,Z5801,Z1624,Z1624⟩,⟨Z2347,Z6951,Z2347,Z2347⟩,Z3325⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3616,(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨(R u52 Z1009 52),Z5167,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1894 u33 33),Z6166,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z7403,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z299,Z3829,Z299,Z299⟩,⟨(R u96 Z1235 96),Z5305,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,Z6602,Z2084,Z2084⟩,⟨Z2991,(R Z7592 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z504 74),Z4745,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u25 Z1479 25),Z5669,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2260 48),Z6810,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3157 u117 117)⟩,⟨⟨Z724,Z4957,Z724,Z724⟩,⟨(R u96 Z1651 96),Z5864,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z6999,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3372⟩⟩,⟨⟨⟨Z173,Z3661,Z173,Z173⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5217,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1943,Z6344,Z1943,Z1943⟩,⟨Z2750,Z7450,Z2750,Z2750⟩⟩,⟨⟨Z331,Z3863,Z331,Z331⟩,⟨(R u25 Z1312 25),Z5370,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2139,Z6650,Z2139,Z2139⟩,⟨Z3031,Z7630,Z3031,Z3031⟩⟩,⟨⟨(R Z591 u10 10),Z4780,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1534 32),Z5705,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,Z6862,Z2304,Z2304⟩,(R Z3210 u118 118)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5042,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5978,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z7036,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3432⟩⟩,⟨⟨⟨Z193,Z3708,Z193,Z193⟩,⟨(R Z1147 u118 118),Z5253,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u35 Z1984 35),Z6410,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7487,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨(R u25 Z1375 25),Z5455,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2176,(R Z6726 u118 118),Z2176,Z2176⟩,⟨Z3055,Z7767,Z3055,Z3055⟩⟩,⟨⟨Z638,Z4854,Z638,Z638⟩,⟨(R u32 Z1577 32),Z5745,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,Z6894,Z2331,Z2331⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z924,Z5069,Z924,Z924⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z6048,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u112 Z2474 112),Z7093,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z5083,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u52 (R u35 Z1821 35) 52),Z6074,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,⟨(R u112 Z2479 112),(R Z7102 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3741,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1173 u55 55),Z5259,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2006 119),Z6420,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2876 119),(R Z7496 u118 118),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z379,Z4172,Z379,Z379⟩,⟨(R (R Z1407 u75 75) u89 89),Z5496,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u74 Z2182 74),Z6734,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3081,Z7802,Z3081,Z3081⟩⟩,⟨⟨Z647,Z4874,Z647,Z647⟩,⟨(R u32 Z1582 32),Z5751,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,Z6932,Z2336,Z2336⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u81 81),Z5141,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1874,Z6130,Z1874,Z1874⟩,⟨(R u113 Z2556 113),Z7155,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,⟨(R u32 Z1206 32),Z5280,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z6542,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7549,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4572,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1446 96),Z5618,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2239 u75 75) u99 99),Z6791,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,(R Z3131 u57 57)⟩,⟨⟨(R Z694 u10 10),Z4927,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1633 32),Z5815,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z6961,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3332⟩⟩,⟨⟨⟨Z155,Z3632,Z155,Z155⟩,⟨Z1021,Z5185,Z1021,Z1021⟩,⟨(R (R Z1920 u69 69) u117 117),Z6298,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u49 Z2687 49),Z7410,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z308,Z3847,Z308,Z308⟩,⟨(R u96 Z1244 96),Z5310,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z6622,Z2110,Z2110⟩,⟨Z2997,(R Z7607 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z510 74),Z4759,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1501 85),Z5684,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2275 112),Z6817,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3175⟩,⟨⟨(R u11 Z741 11),Z4994,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1656 96),Z5871,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z7014,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3390⟩⟩,⟨⟨⟨Z179,Z3670,Z179,Z179⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨(R u119 Z2821 119),Z7465,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z336,Z3870,Z336,Z336⟩,⟨Z1348,Z5393,Z1348,Z1348⟩,⟨(R Z2159 u10 10),(R Z6688 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3041,Z7745,Z3041,Z3041⟩⟩,⟨⟨(R Z616 u75 75),Z4797,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1549 96),Z5714,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,(R Z6875 u118 118),Z2311,Z2311⟩,(R Z3235 u55 55)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5058,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1750,Z6004,Z1750,Z1750⟩,⟨(R u112 Z2435 112),Z7075,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5110,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u52 (R u35 Z1828 35) 52),Z6090,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R u112 Z2483 112),Z7129,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z257,Z3760,Z257,Z257⟩,⟨(R u119 Z1181 119),Z5263,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2018,Z6424,Z2018,Z2018⟩,⟨(R u113 Z2927 113),Z7523,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z385,Z4232,Z385,Z385⟩,⟨(R Z1411 u75 75),Z5526,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u35 (R u11 Z2198 11) 35),Z6741,(R u35 (R u11 Z2198 11) 35),(R u35 (R u11 Z2198 11) 35)⟩,⟨Z3101,Z7815,Z3101,Z3101⟩⟩,⟨⟨Z657,Z4900,Z657,Z657⟩,⟨(R u96 Z1602 96),Z5765,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2340,Z6939,Z2340,Z2340⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 Z993 52),Z5146,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1881,Z6140,Z1881,Z1881⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7165 u118 118),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z292,Z3810,Z292,Z292⟩,⟨(R u32 Z1215 32),Z5289,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z6558,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,(R Z7559 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z495 74),Z4704,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1456 96),Z5649,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6798,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3144⟩,⟨⟨(R u74 Z703 74),Z4932,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1644 96),Z5842,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z6968,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3337⟩⟩,⟨⟨⟨Z160,Z3641,Z160,Z160⟩,⟨Z1036,Z5197,Z1036,Z1036⟩,⟨Z1927,Z6318,Z1927,Z1927⟩,⟨Z2737,(R Z7418 u118 118),Z2737,Z2737⟩⟩,⟨⟨Z315,Z3855,Z315,Z315⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5357,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2130,(R Z6636 u118 118),Z2130,Z2130⟩,⟨Z3006,(R Z7613 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u11 Z522 11),Z4770,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R Z1515 u89 89),Z5695,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),Z6845,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3182⟩,⟨⟨(R Z771 u75 75),Z5012,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5926,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),Z7020,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3397⟩⟩,⟨⟨⟨Z186,Z3691,Z186,Z186⟩,⟨(R Z1119 u21 21),Z5236,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1972,Z6371,Z1972,Z1972⟩,⟨(R u119 Z2831 119),Z7471,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3876,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u74 Z1353 74),Z5413,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2166 74),Z6713,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3047,Z7751,Z3047,Z3047⟩⟩,⟨⟨Z622,Z4836,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5723,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6882,Z2315,Z2315⟩,(R u119 Z3251 119)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5062,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1756,Z6022,Z1756,Z1756⟩,⟨(R u48 Z2457 48),Z7081,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,Z5127,Z968,Z968⟩,⟨(R (R Z1865 u99 99) u116 116),Z6110,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7135,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z262,Z3764,Z262,Z262⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5267,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2032 48),Z6440,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2942 u89 89),Z7529,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z400,Z4352,Z400,Z400⟩,⟨(R u32 Z1425 32),Z5548,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u35 Z2206 35),Z6747,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3108,(R Z7825 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z666 u69 69),Z4910,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1606 96),Z5787,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2344,Z6945,Z2344,Z2344⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u52 Z1002 52),Z5162,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1891,Z6160,Z1891,Z1891⟩,⟨(R u52 Z2646 52),Z7172,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨(R Z296 u69 69),Z3816,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1221 32),Z5302,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z6564,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,Z7566,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z501 74),Z4739,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1466,Z5660,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6804,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u74 Z714 74),Z4940,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1648 96),Z5859,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z6994,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3352⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3647,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1040 u116 116),Z5211,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1934,Z6338,Z1934,Z1934⟩,⟨Z2744,Z7445,Z2744,Z2744⟩⟩,⟨⟨(R Z322 u3 3),Z3860,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1307,Z5363,Z1307,Z1307⟩,⟨Z2135,Z6644,Z2135,Z2135⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7624 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4776,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1531 32),Z5701,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R Z6858 u118 118),Z2295,Z2295⟩,(R Z3205 u118 118)⟩,⟨⟨Z777,Z5027,Z777,Z777⟩,⟨Z1725,Z5958,Z1725,Z1725⟩,⟨(R u48 Z2411 48),(R Z7030 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3427⟩⟩,⟨⟨⟨Z190,Z3703,Z190,Z190⟩,⟨(R u85 Z1127 85),Z5249,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1976 u118 118),Z6392,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7481 u118 118),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3881,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u25 (R u11 Z1372 11) 25),Z5417,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨Z2170,Z6721,Z2170,Z2170⟩,⟨Z3051,(R Z7761 u118 118),Z3051,Z3051⟩⟩,⟨⟨Z632,Z4846,Z632,Z632⟩,⟨(R u32 Z1574 32),Z5740,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,Z6888,Z2328,Z2328⟩,Z3256⟩,⟨⟨Z920,Z5066,Z920,Z920⟩,⟨Z1762,Z6032,Z1762,Z1762⟩,⟨(R u48 Z2471 48),Z7088,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3542,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,Z5133,Z980,Z980⟩,⟨(R (R Z1869 u99 99) u116 116),Z6117,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u113 Z2512 113),Z7149,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z268,Z3771,Z268,Z268⟩,⟨Z1191,Z5274,Z1191,Z1191⟩,⟨(R u48 Z2044 48),Z6448,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,Z7543,Z2962,Z2962⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4496,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1432 32),Z5586,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,Z6785,Z2227,Z2227⟩,⟨Z3121,Z7832,Z3121,Z3121⟩⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨(R u32 Z1627 32),Z5809,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6952,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3326⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z1010,Z5173,Z1010,Z1010⟩,⟨(R Z1896 u33 33),Z6293,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z7404,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R u96 Z1236 96),Z5306,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6610 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2993,Z7594,Z2993,Z2993⟩⟩,⟨⟨(R u74 Z506 74),Z4751,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1482,Z5671,Z1482,Z1482⟩,⟨(R u48 Z2261 48),Z6811,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3158⟩,⟨⟨(R u11 Z735 11),Z4970,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1652 96),Z5865,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z7000,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3375⟩⟩,⟨⟨⟨Z174,Z3663,Z174,Z174⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5224,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1948,Z6346,Z1948,Z1948⟩,⟨Z2754,Z7451,Z2754,Z2754⟩⟩,⟨⟨Z332,Z3864,Z332,Z332⟩,⟨(R u25 Z1314 25),Z5374,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2141,(R Z6680 u118 118),Z2141,Z2141⟩,⟨Z3032,Z7631,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z605 74),Z4782,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1535 32),Z5706,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,(R Z6864 u118 118),Z2305,Z2305⟩,Z3211⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5990,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z7068,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3710,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5254,Z1148,Z1148⟩,⟨(R u35 Z1988 35),Z6412,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2840,Z7488,Z2840,Z2840⟩⟩,⟨⟨Z372,Z4100,Z372,Z372⟩,⟨(R u25 (R u11 Z1376 11) 25),Z5459,(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨(R u74 Z2177 74),Z6728,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u52 Z3060 52),Z7768,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R Z639 u9 9),Z4865,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1578 32),Z5746,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R Z6896 u118 118),Z2332,Z2332⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z927,Z5070,Z927,Z927⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z6050,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2475 112),Z7094,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5097,Z936,Z936⟩,⟨(R u35 Z1822 35),Z6076,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2480 112),Z7104,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3756,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1175 85),Z5260,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2007,Z6421,Z2007,Z2007⟩,⟨(R (R Z2892 u116 116) u118 118),Z7498,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z380,Z4192,Z380,Z380⟩,⟨(R Z1408 u89 89),Z5505,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2183,Z6735,Z2183,Z2183⟩,⟨Z3088,(R Z7809 u118 118),Z3088,Z3088⟩⟩,⟨⟨Z651,Z4875,Z651,Z651⟩,⟨(R u96 Z1599 96),Z5752,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,Z6933,Z2337,Z2337⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z5143,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1875,Z6131,Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z7156,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z3799,Z287,Z287⟩,⟨(R u32 Z1209 32),Z5284,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),Z6544,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,Z7550,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z489 74),Z4604,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1450 96),Z5624,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2240 u75 75) u99 99),Z6792,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3132⟩,⟨⟨Z695,Z4928,Z695,Z695⟩,⟨(R u32 Z1635 32),Z5816,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2360 48),Z6963,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3333⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,⟨Z1023,Z5186,Z1023,Z1023⟩,⟨(R (R Z1922 u69 69) u117 117),Z6300,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u49 Z2698 49),Z7413,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z309,Z3848,Z309,Z309⟩,⟨(R u96 Z1245 96),Z5312,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,Z6624,Z2116,Z2116⟩,⟨Z2998,Z7609,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z511 74),Z4762,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1506 85),Z5692,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2279 112),Z6840,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3176⟩,⟨⟨Z748,Z5001,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5872,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z7015,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3393⟩⟩,⟨⟨⟨Z183,Z3675,Z183,Z183⟩,⟨Z1113,Z5230,Z1113,Z1113⟩,⟨Z1959,Z6363,Z1959,Z1959⟩,⟨(R u119 Z2822 119),Z7466,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z343,Z3871,Z343,Z343⟩,⟨(R u74 Z1349 74),Z5394,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2162 u10 10),Z6704,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3044,Z7746,Z3044,Z3044⟩⟩,⟨⟨Z618,Z4804,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5716,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R Z6876 u118 118),Z2312,Z2312⟩,(R Z3236 u55 55)⟩,⟨⟨Z883,Z5059,Z883,Z883⟩,⟨Z1752,(R Z6010 u118 118),Z1752,Z1752⟩,⟨(R u112 Z2436 112),(R Z7077 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3503,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5116,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u52 Z1834 52),Z6092,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u112 Z2484 112),Z7130,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z258,Z3761,Z258,Z258⟩,⟨(R u119 Z1184 119),Z5264,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2019 119),(R Z6430 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2930 113),Z7524,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z386,Z4236,Z386,Z386⟩,⟨(R (R Z1412 u75 75) u89 89),Z5537,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u35 Z2203 35),(R Z6743 u118 118),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R Z3103 u116 116),Z7816,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z660,Z4903,Z660,Z660⟩,⟨(R u96 Z1603 96),Z5778,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,(R Z6941 u118 118),Z2341,Z2341⟩,Z3319⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3589,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u52 Z996 52),Z5147,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1885,Z6142,Z1885,Z1885⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7166 u118 118),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z293,Z3811,Z293,Z293⟩,⟨(R u32 Z1216 32),Z5293,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z6560,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,(R Z7560 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z497 74),Z4720,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1457 96),Z5653,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6799,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3147⟩,⟨⟨(R u74 Z704 74),Z4933,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1645 96),Z5849,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6969,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3339⟩⟩,⟨⟨⟨Z161,Z3642,Z161,Z161⟩,⟨(R Z1037 u116 116),Z5198,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1930,Z6322,Z1930,Z1930⟩,⟨Z2738,Z7420,Z2738,Z2738⟩⟩,⟨⟨Z316,Z3856,Z316,Z316⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5359,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2131,Z6641,Z2131,Z2131⟩,⟨Z3009,Z7615,Z3009,Z3009⟩⟩,⟨⟨(R u11 Z531 11),Z4773,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1520 32),Z5696,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6846,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3184⟩,⟨⟨(R Z772 u75 75),Z5015,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5942,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),Z7021,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3399⟩⟩,⟨⟨⟨Z187,Z3697,Z187,Z187⟩,⟨(R u85 Z1122 85),Z5242,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1973 u118 118),Z6373,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2832 119),Z7472,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3878,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1355 u89 89),Z5414,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2167,Z6716,Z2167,Z2167⟩,⟨Z3048,Z7752,Z3048,Z3048⟩⟩,⟨⟨Z626,Z4839,Z626,Z626⟩,⟨(R u96 Z1560 96),Z5724,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z6883,Z2319,Z2319⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5063,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1759,Z6024,Z1759,Z1759⟩,⟨(R u48 Z2461 48),Z7082,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5128,Z969,Z969⟩,⟨(R Z1866 u99 99),Z6113,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2506 113),Z7136,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3765,Z263,Z263⟩,⟨(R u85 Z1188 85),Z5271,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2035 48),Z6442,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z7530,Z2946,Z2946⟩⟩,⟨⟨Z403,Z4452,Z403,Z403⟩,⟨(R u32 Z1426 32),Z5558,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 (R u11 Z2207 11) 35),Z6779,(R u35 (R u11 Z2207 11) 35),(R u35 (R u11 Z2207 11) 35)⟩,⟨Z3109,(R Z7826 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R Z668 u69 69),Z4911,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1607 96),Z5788,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2345,Z6946,Z2345,Z2345⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u52 Z1005 52),Z5163,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1892 u33 33),Z6162,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u52 Z2647 52),Z7398,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R Z297 u69 69),Z3817,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1229 96),Z5303,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z6566,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2989,Z7589,Z2989,Z2989⟩⟩,⟨⟨(R u74 Z502 74),Z4741,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u25 Z1472 25),Z5666,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2255 48),Z6805,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u74 Z715 74),Z4942,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1649 96),Z5860,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R Z6996 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3357⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3649,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1041 u116 116),Z5213,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1936,Z6340,Z1936,Z1936⟩,⟨Z2748,Z7446,Z2748,Z2748⟩⟩,⟨⟨(R Z323 u3 3),Z3861,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u25 Z1309 25),Z5368,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2136,Z6646,Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7625 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4778,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1532 32),Z5702,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,Z6860,Z2300,Z2300⟩,(R Z3206 u118 118)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5028,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1727,Z5970,Z1727,Z1727⟩,⟨(R u112 Z2428 112),Z7034,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3428⟩⟩,⟨⟨⟨Z191,Z3704,Z191,Z191⟩,⟨(R u85 Z1129 85),Z5250,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,Z6396,Z1977,Z1977⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7482 u118 118),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,⟨(R u25 Z1373 25),Z5448,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u74 Z2171 74),Z6723,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3052,(R Z7762 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z633,Z4848,Z633,Z633⟩,⟨(R u32 Z1575 32),Z5743,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z6891,Z2329,Z2329⟩,Z3260⟩,⟨⟨Z922,Z5067,Z922,Z922⟩,⟨Z1763,Z6042,Z1763,Z1763⟩,⟨(R u112 Z2472 112),(R Z7090 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3553,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨(R Z983 u81 81),Z5137,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1870 u116 116),Z6118,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2513 113),Z7150,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z269,Z3773,Z269,Z269⟩,⟨(R u119 Z1192 119),Z5275,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2045 48),Z6537,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,Z7544,Z2965,Z2965⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4512,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1440 96),Z5597,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2236 u99 99),Z6786,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3125,(R Z7847 u118 118),Z3125,Z3125⟩⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R u32 Z1628 32),Z5810,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),(R Z6954 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3327⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨Z1016,Z5178,Z1016,Z1016⟩,⟨(R Z1897 u33 33),Z6294,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R Z7406 u118 118),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z302,Z3831,Z302,Z302⟩,⟨(R u96 Z1238 96),Z5307,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6612 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2994,Z7595,Z2994,Z2994⟩⟩,⟨⟨(R u74 Z507 74),Z4756,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u25 Z1485 25),Z5674,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2269 112),(R Z6813 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3163⟩,⟨⟨(R u11 Z736 11),Z4989,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1653 96),Z5868,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z7009,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3384⟩⟩,⟨⟨⟨Z175,Z3665,Z175,Z175⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5225,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨(R Z2755 u50 50),Z7452,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z333,Z3866,Z333,Z333⟩,⟨(R u25 Z1316 25),Z5381,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2142,(R Z6682 u118 118),Z2142,Z2142⟩,⟨Z3035,Z7632,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z606 74),Z4787,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1546 96),Z5707,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,Z6866,Z2306,Z2306⟩,(R Z3232 u55 55)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5055,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5992,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z7069,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3715,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1165,Z5255,Z1165,Z1165⟩,⟨(R u35 Z1990 35),Z6417,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u52 Z2852 52),Z7491,(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨Z374,Z4104,Z374,Z374⟩,⟨(R u11 Z1380 11),Z5476,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u74 Z2178 74),Z6729,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u52 Z3061 52),(R Z7798 u118 118),(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R Z640 u9 9),Z4868,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1579 32),Z5747,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,Z6898,Z2333,Z2333⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z930 u81 81),Z5071,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z6062,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2476 112),Z7097,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44126 ok44126)
