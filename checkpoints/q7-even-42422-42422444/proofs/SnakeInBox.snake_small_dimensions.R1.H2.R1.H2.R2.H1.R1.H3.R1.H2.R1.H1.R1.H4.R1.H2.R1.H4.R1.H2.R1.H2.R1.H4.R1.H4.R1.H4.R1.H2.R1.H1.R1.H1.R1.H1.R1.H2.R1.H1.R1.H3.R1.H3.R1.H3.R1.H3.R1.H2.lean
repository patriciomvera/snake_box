import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s31570 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 6789194545579406164104) (lf 8855148809891132719132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906513101) (lf 1157515273717448718) (lf 15906513101) (lf 15906513101)) (node (lf 1135039063399170220) (lf 9224119712466432475150) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 774704907479523460) (lf 954842291477438480) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 434213) (lf 7896017198347805163550) (lf 434213) (lf 434213)) (node (lf 5973385237) (lf 891802896977936420) (lf 5973385237) (lf 5973385237)) (node (lf 113643749955258445145505848) (lf 747687700647411734) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759301653) (lf 927837185984978990) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091067) (lf 8043600170231632674868) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 1044909887320129544) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 9076689887159191650340) (lf 3219847) (lf 3219847))) (node (node (lf 999903581619609754) (lf 7822230214356251344912) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111747289221) (lf 9298113889528636407886) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 7305649320498383061004) (lf 15906676933) (lf 15906676933)) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 11879686285) (lf 6862999529118679597084) (lf 11879686285) (lf 11879686285)) (node (lf 1504246261309030414) (lf 1125988427059118094) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 62129722695761) (lf 91262015422484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43433863667727) (lf 711654507528044572) (lf 43433863667727) (lf 43433863667727)) (node (lf 7986405399) (lf 9150422816960100646942) (lf 7986405399) (lf 7986405399)) (node (lf 12618104419557713690646) (lf 1157562554328760358) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 69827243499579) (lf 1126007667169984534) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859676187) (lf 1135007169977540662) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 9371900851529957670964) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 8707610875103090622472) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 9224416963235979001894) (lf 3260681) (lf 3260681))) (node (node (lf 160532187643941) (lf 6641530511643681980440) (lf 160532187643941) (lf 160532187643941)) (node (lf 1035945575865450695) (lf 141302814277665) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642281) (lf 8560181039900245147660) (lf 66528037642281) (lf 66528037642281)) (lf 3277107))) (node (node (node (lf 110511187370119) (lf 3309943) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819226791) (lf 8043618171436002656284) (lf 12819226791) (lf 12819226791)) (node (lf 5436465169) (lf 141303082745876) (lf 5436465169) (lf 5436465169)) (node (lf 204517485248564) (lf 1044925280483049492) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 44531361898505) (lf 783713201077731358) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639157) (lf 9372080983420424912926) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1157554862176436328) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 7305658335394219212826) (lf 2072701) (lf 2072701))) (node (node (lf 837756402579759250) (lf 1117005965339246659) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1056817) (lf 8855401025763917086774) (lf 1056817) (lf 1056817)) (node (lf 778329) (lf 8707502790911056789516) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 9224434995226674561094) (lf 3178773) (lf 3178773))) (node (node (lf 161631833538599) (lf 6641602569237720039448) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527523827993837576) (lf 1044923633363648520) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150666052579048063144) (lf 1044913185855012878) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661))) (node (node (node (lf 15944059559947) (lf 3506557) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702701) (lf 9371927859933582409756) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 137449758998550) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672183) (lf 1062958370958917652) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46732801155093) (lf 1116985074618228776) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845873339) (lf 9372026945722454507560) (lf 16845873339) (lf 16845873339)) (node (lf 16846135515) (lf 9076428662987640897544) (lf 16846135515) (lf 16846135515)) (node (lf 14093889002893577273406) (lf 9076861018447473901594) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 990895282853224602) (lf 7822104113566684741648) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105505) (lf 8855419042361449857082) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 882782497342144524) (lf 1810593) (lf 1810593)) (lf 3293467)) (node (node (lf 26940786647049) (lf 8043681219631762702360) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 882794047046451212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788193594314407980) (lf 7305604285601620901902) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123400) (lf 6862945485923151052828) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758931085) (lf 1157532865903755278) (lf 13758931085) (lf 13758931085)) (node (lf 17114734767) (lf 9076680867865308987406) (lf 17114734767) (lf 17114734767))) (node (node (lf 918828892453707908) (lf 1116971880478695440) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557072917) (lf 7600878300367170224158) (lf 3557072917) (lf 3557072917)) (node (lf 14564368581) (lf 1157560355171254308) (lf 14564368581) (lf 14564368581)) (node (lf 1153058410315055288) (lf 1062939679260966934) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84626873552489231146975240) (lf 819754092724666420) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091053) (lf 7822320306140008218676) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 738665108095549448) (lf 14832853197) (lf 14832853197)) (node (lf 3285391) (lf 9076861023945032040484) (lf 3285391) (lf 3285391))) (node (node (lf 270367) (lf 9150404794865009737744) (lf 270367) (lf 270367)) (node (lf 1026932878649892996) (lf 9298122900026426048596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908967) (lf 9224110704167666089996) (lf 1908967) (lf 1908967)) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906218149) (lf 9150395794262824747036) (lf 15906218149) (lf 15906218149)) (node (lf 1712335) (lf 90170758299668) (lf 1712335) (lf 1712335)) (node (lf 111225898279994892218925104) (lf 129749620015124) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9961593105864873598986) (lf 819740898585133084) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135802505322663) (lf 8043681222930297585694) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716439) (lf 1044942876494856260) (lf 16577716439) (lf 16577716439)) (node (lf 13946297033705294348346) (lf 1126008766681628694) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 32437673615371) (lf 981886979388497978) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819292319) (lf 9372080995515052818484) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 9076680864566774104072) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 8560181070686570725444) (lf 3293453) (lf 3293453))) (node (node (lf 99517145063557) (lf 8043483061248158040088) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575865442438) (lf 725157614459142152) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621357445551554600) (lf 8707908114877520871436) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375425))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433743) (lf 9371783744745506291740) (lf 1433743) (lf 1433743)) (node (lf 7583965257) (lf 88521021014038) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 882796790993436692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907356971112272592904) (lf 900806791725080606) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622761) (lf 7896017203845363302440) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 1157562558757945448) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019293) (lf 9224119719063502241818) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 981886983952621714) (lf 1144030862041055299) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564849) (lf 9150666024534118629430) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 693631310173995020) (lf 729169) (lf 729169)) (lf 3211543)) (node (node (lf 127005875364007) (lf 7379508360984463310872) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 1157560353292206088) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 693632409685639182) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260743))) (node (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 7379454321087469649950) (lf 11879686313) (lf 11879686313)) (node (lf 14698586259) (lf 1157516374034399258) (lf 14698586259) (lf 14698586259)) (node (lf 140204310421687) (lf 1126027458379579412) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1243039680132481045) (lf 900814488306475052) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1126004373065261210) (lf 7822230229749414133804) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 2056411) (lf 6051171642093026263048) (lf 2056411) (lf 2056411)) (node (lf 2105473) (lf 7305658340891777351716) (lf 2105473) (lf 2105473))) (node (node (lf 17044242358287) (lf 6862891436130552741904) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 1107962482066112524) (lf 2105553) (lf 2105553)) (lf 3490077)) (node (node (lf 101716168335525) (lf 6198817663272125448220) (lf 101716168335525) (lf 101716168335525)) (node (lf 1687756) (lf 1044923633632083980) (lf 1687756) (lf 1687756)) (node (lf 132507057823949) (lf 6125057700878335901710) (lf 132507057823949) (lf 132507057823949)) (lf 3473749)))) (node (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 1523884) (lf 6862963500321660567580) (lf 1523884) (lf 1523884)) (node (lf 130306155323589) (lf 1157533965415399438) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503843503) (lf 9076689875064563744782) (lf 15503843503) (lf 15503843503))) (node (node (lf 25839664226315) (lf 774702703288090648) (lf 25839664226315) (lf 25839664226315)) (node (lf 12349513892) (lf 9371765731446508404766) (lf 12349513892) (lf 12349513892)) (node (lf 65426915254343) (lf 891803996489564198) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827377979499) (lf 891803990382395414) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 101165808427144) (lf 963869282075697204) (lf 101165808427144) (lf 101165808427144)) (node (lf 4228341791) (lf 7822338320538517733428) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 7231817306008113594376) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 9076680881059448520742) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 7896107262643771342864) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 9298276037806919712880) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023655) (lf 8707610877302113878028) (lf 2023655) (lf 2023655)) (lf 3457325))) (node (node (node (lf 1188972293469110281) (lf 3178869) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 130303739076749) (lf 7896026204447548293148) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893165199) (lf 107756703195156) (lf 13893165199) (lf 13893165199)) (node (lf 16846348531) (lf 882790193923571732) (lf 16846348531) (lf 16846348531))) (node (node (lf 783713206245908614) (lf 927827290380328988) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135252279746726) (lf 8043708244528061857822) (lf 135252279746726) (lf 135252279746726)) (node (lf 5973401673) (lf 1157552660871446598) (lf 5973401673) (lf 5973401673)) (node (lf 139105067032763) (lf 6125057707475405668378) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10404224882845128286218) (lf 963880277192015939) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325151) (lf 9297996782744185028662) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 9224479997138087886856) (lf 14967070879) (lf 14967070879)) (node (lf 3260687) (lf 8707908145663846449220) (lf 3260687) (lf 3260687))) (node (node (lf 1026915284316102788) (lf 6641539518842936737816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259987013) (lf 88519813021704) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 9224434963340837355532) (lf 132506789388457) (lf 132506789388457)) (lf 3506497))) (node (node (node (lf 7379454313395251101828) (lf 3244411) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 8043708243428550230044) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 141298384551958) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923154006) (lf 1107976775717404692) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 79724190736521) (lf 981871586225709086) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 9150404808059149271080) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 630578715964833800) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606910172) (lf 9076680874462378754074) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129237069845) (lf 1117024657037197379) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548465) (lf 9372080996614564446262) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 891789696731086860) (lf 1827037) (lf 1827037)) (lf 3408153)) (node (node (lf 1035927981531652230) (lf 9297969744653746339864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 88520081440780) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 891790796242731022) (lf 68726792478797) (lf 68726792478797)) (lf 3424585))) (node (node (node (lf 9887797121271134789642) (lf 702640711203520528) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16174686353) (lf 8043555122140730982430) (lf 16174686353) (lf 16174686353)) (node (lf 16309215379) (lf 1044923634571608090) (lf 16309215379) (lf 16309215379)) (node (lf 9372063017957968232630) (lf 738675003700232214) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832447000599) (lf 963864884029186092) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 9372080991117006307372) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 8559928836122088685576) (lf 1810525) (lf 1810525)) (node (lf 1056881) (lf 9224119724561060380708) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915343) (lf 6862900443329807499280) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459208065542299714) (lf 9298113886230101524552) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 23757406274) (lf 7231817308207136849932) (lf 23757406274) (lf 23757406274)) (lf 3195173)) (node (node (lf 128104984289447) (lf 6715326497336932417564) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162629) (lf 1107974028415385612) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 8707601871202370748430) (lf 132507057627309) (lf 132507057627309)) (lf 3490135)))) (node (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 6862972507520915324956) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 1062938032275816462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131956832059566) (lf 9224434964440348983310) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 43433863553039) (lf 981868287690825752) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655847) (lf 7822257243650597011486) (lf 3825655847) (lf 3825655847)) (node (lf 65426780905495) (lf 1157554857747251238) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732002875) (lf 891820483057057814) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 972878685320454280) (lf 1144013269854871604) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228243487) (lf 9298086853637220974644) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 7231862342004387381256) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 9076689888258703278118) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 9372080975723843518480) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195970) (lf 88519813898248) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16577781927) (lf 8560172032700990390284) (lf 16577781927) (lf 16577781927)) (lf 3440943))) (node (node (node (lf 84122371432583) (lf 3342709) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142112670088899641358) (lf 7527109337371195686940) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893165199) (lf 141300532297748) (lf 13893165199) (lf 13893165199)) (node (lf 8389599285) (lf 1125984577425457172) (lf 8389599285) (lf 8389599285))) (node (node (lf 927837191354310790) (lf 1116978477548462108) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825639449) (lf 8855419026968287068190) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 1157560357452955718) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513274) (lf 8707601877799440515098) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 120407060603027) (lf 1080976068271767619) (lf 120407060603027) (lf 120407060603027)) (node (lf 1056831) (lf 9371864823832450269238) (lf 1056831) (lf 1056831)) (node (lf 17114587343) (lf 6124958620587021942796) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 9224480030123436720196) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 6641584554839210524696) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 1157516372826439688) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803241) (lf 738668406630416398) (lf 136905372803241) (lf 136905372803241)) (lf 3195205))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 9371909845535072895004) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 141302814277654) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538391) (lf 1062957271447273492) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7674638256168252833928) (lf 774711499381112872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624059232283) (lf 8855274917277769089064) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 7231754255613330292744) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153060608667254972) (lf 9076689881661633511450) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 85837127663781805736280076) (lf 1144052852273938499) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 8043699252721969889338) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 1125976880844013580) (lf 1826977) (lf 1826977)) (lf 3522841)) (node (node (lf 22542605918217) (lf 7379535382582227583000) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 738678858970333196) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1125977980355657742) (lf 68727060930605) (lf 68727060930605)) (lf 3391821))) (node (node (node (lf 95118293049477) (lf 837748700024881168) (lf 95118293049477) (lf 95118293049477)) (node (lf 20535787572) (lf 6715425577628246376478) (lf 20535787572) (lf 20535787572)) (node (lf 133055269994642) (lf 1157560354500165658) (lf 133055269994642) (lf 133055269994642)) (node (lf 2039929) (lf 1044919782924828694) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033067543) (lf 1144008871808360492) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107741) (lf 9372080992216517935150) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 738665108095533064) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 9076680879959936892964) (lf 2105585) (lf 2105585))) (node (node (lf 52231030431767) (lf 6641584550441164013584) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 9372081006510169096264) (lf 125907840344261) (lf 125907840344261)) (node (lf 16242229476) (lf 9076491715581447454732) (lf 16242229476) (lf 16242229476)) (lf 3326245)) (node (node (lf 97318121808009) (lf 7600770212876601507868) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249052440094493409292) (lf 88520215674894) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104127393965) (lf 7305658328797149446158) (lf 139104127393965) (lf 139104127393965)) (lf 3408225))))) (node (node (node (node (node (lf 17314627594) (lf 3539297) (lf 17314627594) (lf 17314627594)) (node (lf 8560118009301034123428) (lf 9150296715071022415900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432077) (lf 747686058359308302) (lf 14027432077) (lf 14027432077)) (node (lf 1135037413527748780) (lf 7305793436785970806798) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918820095555379332) (lf 963849490866397200) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 434197) (lf 8043591150937750011934) (lf 434197) (lf 434197)) (node (lf 6241820693) (lf 1157552658589745188) (lf 6241820693) (lf 6241820693)) (node (lf 136905775456473) (lf 882795691481792534) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48929945346069) (lf 963865983540813870) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 9371765743541136310324) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 1062924286098046984) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 9224263839749136498724) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104910) (lf 9150395787665754980368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 9298276019115222040654) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 8560027917512914272268) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 7379508363183486566428) (lf 15906250925) (lf 15906250925)) (node (lf 12322848423588720590862) (lf 10804707348) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129722695729) (lf 107756703105044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9961448981879765196810) (lf 774704902311346204) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 34638307581975) (lf 9297996769550045495326) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384967) (lf 891820483057057825) (lf 14564384967) (lf 14564384967)) (node (lf 67627146502203) (lf 1044943972181000214) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 32437539397643) (lf 918836583665786938) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819325087) (lf 9150548929844295155764) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 9224119709167897591816) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 9076861025044543668262) (lf 3293449) (lf 3293449))) (node (node (lf 160532187676709) (lf 6715317487938654404632) (lf 160532187676709) (lf 160532187676709)) (node (lf 963883583378350214) (lf 137449759055994) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 62129453998121) (lf 8707754992490189996044) (lf 62129453998121) (lf 62129453998121)) (lf 3309875))) (node (node (node (lf 110512261111943) (lf 3342711) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745419407) (lf 8855274910680699322396) (lf 11745419407) (lf 11745419407)) (node (lf 5436448841) (lf 135250735710228) (lf 5436448841) (lf 5436448841)) (node (lf 204517216518196) (lf 1062939679260966932) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 26939175837705) (lf 810734798842003486) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 7379508369780556333096) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 1108013062487457896) (lf 14564384969) (lf 14564384969)) (node (lf 8389615725) (lf 8560036932408750424090) (lf 8389615725) (lf 8389615725))) (node (node (lf 981871590655615122) (lf 981901273039798339) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 96718788214909369626001440) (lf 9150548930943806783542) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 9076437672385918910476) (lf 778321) (lf 778321)) (node (lf 3277077) (lf 9224480031222948347974) (lf 3277077) (lf 3277077))) (node (node (lf 100617059377319) (lf 7822194189957278826520) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877768) (lf 1157552656710696968) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 1062927584632930318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439))) (node (node (node (lf 42333143932939) (lf 3539325) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879702697) (lf 9372080982320913285148) (lf 11879702697) (lf 11879702697)) (node (lf 14698602709) (lf 141304022384662) (lf 14698602709) (lf 14698602709)) (node (lf 136905775440055) (lf 1107994367903711252) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 46732801187861) (lf 1134999473396146216) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325083) (lf 9298275998224501112872) (lf 12819325083) (lf 12819325083)) (node (lf 14832853147) (lf 9224002615577585745928) (lf 14832853147) (lf 14832853147)) (node (lf 14093889002893308837950) (lf 9224434971037418749978) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8117414157133615939724) (lf 7895891089861657165840) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 9150566947541339553850) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 891789696731103244) (lf 1777873) (lf 1777873)) (lf 3391773)) (node (node (lf 57727112224777) (lf 9298059816646293913624) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 1157532865769537548) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429734148749316948012) (lf 8559982882616152113166) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3457359)))) (node (node (node (node (lf 9798992004) (lf 3260771) (lf 9798992004) (lf 9798992004)) (node (lf 8560118009301034107016) (lf 7379454319987958022172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906611405) (lf 891790796242821134) (lf 15906611405) (lf 15906611405)) (node (lf 16174932143) (lf 9224254820455253835790) (lf 16174932143) (lf 16174932143))) (node (node (lf 7527046286980976582788) (lf 1134986279256612880) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103366442524836) (lf 7896026205547059920926) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832804037) (lf 1125990077601628196) (lf 14832804037) (lf 14832804037)) (node (lf 9445854497302006923448) (lf 1107975676205760534) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107210772) (lf 837768491234181172) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 8043681235024925491252) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 882780298318888968) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 9224480012531250675748) (lf 3293443) (lf 3293443))) (node (node (lf 270365) (lf 9371765723749927010320) (lf 270365) (lf 270365)) (node (lf 1026937276696404100) (lf 9372081013107238862932) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577798375) (lf 7231871351402665394188) (lf 16577798375) (lf 16577798375)) (lf 3506473))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992653) (lf 9297969746852769595420) (lf 12684992653) (lf 12684992653)) (node (lf 14027448463) (lf 141298250317844) (lf 14027448463) (lf 14027448463)) (node (lf 16175177961) (lf 137447140933652) (lf 16175177961) (lf 16175177961))) (node (node (lf 96217938927759) (lf 837755297094647836) (lf 96217938927759) (lf 96217938927759)) (node (lf 104465954168998) (lf 9298059819944828796958) (lf 104465954168998) (lf 104465954168998)) (node (lf 16577650887) (lf 1157554859760517188) (lf 16577650887) (lf 16577650887)) (node (lf 13946306040904549089338) (lf 1062977062656868374) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 50029859659787) (lf 1116994970222878778) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325175) (lf 7896044233139708969014) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 8707754990291166740488) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 8707755023276515573828) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 9297861658262689251352) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1157503178686709768) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 9076842996352382992396) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015105872015) (lf 8043681221830785957916) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 90170758299670) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 891803990382395412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072140) (lf 927828389891956766) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 7379517376979811090472) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 1157560360003092588) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019261) (lf 7305793443383040573466) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 1080981565829988419) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 738667307118788620) (lf 1056857) (lf 1056857)) (lf 3277079)) (node (node (lf 1035927981531660455) (lf 7822230218754297856024) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 110514274869385) (lf 1125988426656464904) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255283307) (lf 738668406630432782) (lf 8255283307) (lf 8255283307)) (lf 3293511))) (node (node (node (lf 9887652997286160605194) (lf 3473791) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879686289) (lf 7895963155152276619294) (lf 11879686289) (lf 11879686289)) (node (lf 16309198995) (lf 882794047985975322) (lf 16309198995) (lf 16309198995)) (node (lf 140204310192311) (lf 1108015258624950292) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1243039680132513813) (lf 918828887084392492) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094124085) (lf 9371765739143089799212) (lf 4094124085) (lf 4094124085)) (node (lf 1794203) (lf 6124958618387998687240) (lf 1794203) (lf 1794203)) (node (lf 1056895) (lf 8560036937906308562980) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870935) (lf 7379400270195359711248) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 9372080998813587701818) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 1125976880844029964) (lf 1712289) (lf 1712289)) (lf 3359007)) (node (node (lf 92919941079177) (lf 6346391615862070296604) (lf 92919941079177) (lf 92919941079177)) (node (lf 1786060) (lf 1157552656979132428) (lf 1786060) (lf 1786060)) (node (lf 132507057823917) (lf 7231862345302922264590) (lf 132507057823917) (lf 132507057823917)) (lf 3359063)))) (node (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 1523886) (lf 7822194192156302082076) (lf 1523886) (lf 1523886)) (node (lf 114912724033677) (lf 1044923633766301710) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114456239) (lf 9224263827654508593166) (lf 17114456239) (lf 17114456239))) (node (node (lf 43431850270731) (lf 810731500307120152) (lf 43431850270731) (lf 43431850270731)) (node (lf 12617949348) (lf 7379535385880762466334) (lf 12617949348) (lf 12617949348)) (node (lf 65426915254295) (lf 1157533967026012198) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827377979483) (lf 1044926379994693654) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118757994471560) (lf 1080962874132160564) (lf 118757994471560) (lf 118757994471560)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 7305604282303086018568) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 9224254833649393369126) (lf 3416479) (lf 3416479))) (node (node (lf 1319069) (lf 8043681215233716191248) (lf 1319069) (lf 1319069)) (node (lf 12027664488512367419458) (lf 9372063014101892137072) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1892551) (lf 9076545758776975998988) (lf 1892551) (lf 1892551)) (lf 3506477))) (node (node (node (lf 1188989885655154697) (lf 3228021) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8707709976289488437388) (lf 8043600157037493141532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827023) (lf 107762944606228) (lf 1827023) (lf 1827023)) (node (lf 2023667) (lf 891797393312530452) (lf 2023667) (lf 2023667))) (node (node (lf 927828394321764486) (lf 954848888547205148) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135252682399910) (lf 8043735266125826129950) (lf 135252682399910) (lf 135252682399910)) (node (lf 8120901719) (lf 1062958374515998790) (lf 8120901719) (lf 8120901719)) (node (lf 140204578857179) (lf 7231862351899992031258) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10404368998033204142090) (lf 1080973869248479299) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516157) (lf 8855337975369133785142) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 639588114242846732) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 9076843027138708570180) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682362613892) (lf 6862900447727854010392) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 40136939708425) (lf 725164211529007112) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 9224479999337111142412) (lf 136904835899593) (lf 136904835899593)) (lf 3522881))) (node (node (node (lf 7379454317793297612932) (lf 3277179) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719377) (lf 8043735265026314502172) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 107762944606230) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 1125991174495322132) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674566190327676371080) (lf 1080950779504255006) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 9371765736944066543656) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 5682227753418909384712) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606910140) (lf 9224254827052323602458) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537051025421) (lf 1135039055815114819) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 8043681238323460374586) (lf 1548449) (lf 1548449)) (node (lf 1827033) (lf 1044912086343385100) (lf 1827033) (lf 1827033)) (lf 3424537)) (node (node (lf 1384489) (lf 7379517368183718068248) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 141296639574028) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478765) (lf 1044913185855029262) (lf 68726792478765) (lf 68726792478765)) (lf 3457353))) (node (node (node (lf 95118293082253) (lf 711647910458277904) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873589) (lf 6862972508620426952734) (lf 3959873589) (lf 3959873589)) (node (lf 16309248147) (lf 1157552657918656538) (lf 16309248147) (lf 16309248147)) (node (lf 9150697582724241866934) (lf 747682203089190934) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832447049751) (lf 1080958476085649452) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 8043618181331607306286) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 8707502788712033533960) (lf 6241869909) (lf 6241869909)) (node (lf 2105599) (lf 7305793448880598712356) (lf 2105599) (lf 2105599))) (node (node (lf 52231030431771) (lf 7379409277394614468624) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463588810818) (lf 9298239987019668127816) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1892581) (lf 7305604284502109274124) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 101716168335497) (lf 6862900449926877265948) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468997) (lf 1125988426924900364) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 9076536752677232869390) (lf 139104127590605) (lf 139104127590605)) (lf 3539287)))) (node (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865974057410572) (lf 7379481341585722294300) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1695823) (lf 1062927586042937358) (lf 1695823) (lf 1695823)) (node (lf 139654084542638) (lf 9224480000436622770190) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 25840603750411) (lf 1116976278525206552) (lf 25840603750411) (lf 25840603750411)) (node (lf 4228309031) (lf 7896044219945569435678) (lf 4228309031) (lf 4228309031)) (node (lf 12618104422856315822150) (lf 1107976778603741222) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727731871803) (lf 1044942872669356054) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1269787) (lf 927841584031490102) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 8043735278220454035508) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 7305649318299359805448) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 9224263840848648126502) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 5829873772398985314328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757849154) (lf 88520082333708) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15503777959) (lf 8707745985290935238668) (lf 15503777959) (lf 15503777959)) (lf 3506479))) (node (node (node (lf 92918464454791) (lf 3211639) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702695) (lf 7600896313666168111132) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 127554154201108) (lf 1712209) (lf 1712209)) (node (lf 8120868917) (lf 747687700647411732) (lf 8120868917) (lf 8120868917))) (node (node (lf 1187857) (lf 1134992876326379548) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 9150566932148176764958) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 1126008766681628705) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 9076536759274302636058) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120409073885339) (lf 1135019264605519939) (lf 120409073885339) (lf 120409073885339)) (node (lf 499769) (lf 7896134305132256542774) (lf 499769) (lf 499769)) (node (lf 14966972575) (lf 7231763265011608305676) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 8707908146763358076998) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348211239) (lf 6715371531134182948888) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 882794046778015752) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 747675606019375118) (lf 132506789159081) (lf 132506789159081)) (lf 3227973))) (node (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 3288670225) (lf 8855419025868775440412) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 129753177489430) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538359) (lf 1107993268392067092) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269907) (lf 810740296400142376) (lf 1269907) (lf 1269907)) (node (lf 67624193450011) (lf 9150422822457658785832) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195803) (lf 7305541231908302716936) (lf 67626341195803) (lf 67626341195803)) (node (lf 2089087) (lf 9224263834251578359834) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736230924) (lf 5829855753602429288464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 8043708259921224646714) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 693631310174011404) (lf 1810649) (lf 1810649)) (lf 3195163)) (node (node (lf 57727112241189) (lf 8043618169236979400728) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 1157515273583230988) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 6051225688587089690638) (lf 62129722466349) (lf 62129722466349)) (lf 3457357))) (node (node (node (lf 112710479093893) (lf 900799095143686160) (lf 112710479093893) (lf 112710479093893)) (node (lf 20535787574) (lf 6862999530218191224862) (lf 20535787574) (lf 20535787574)) (node (lf 133055538430098) (lf 1125988427864424474) (lf 133055538430098) (lf 133055538430098)) (node (lf 8121147497) (lf 1062934181702746134) (lf 8121147497) (lf 8121147497))) (node (node (lf 1252047979033116695) (lf 810743594935025710) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107381) (lf 7379517383576880857140) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 747672307484491784) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 9224254832549881741348) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550765582) (lf 7379454313390888255504) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377215173) (lf 9372062994310682837068) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 9224065668171392303116) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 101716168319113) (lf 7822131141761518780444) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802504204) (lf 141296773808142) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135039063399366860) (lf 8560036925811680657422) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 9297870667660967264284) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14832738501) (lf 1157516373229092878) (lf 14832738501) (lf 14832738501)) (node (lf 16175128751) (lf 8560172033800502018062) (lf 16175128751) (lf 16175128751))) (node (node (lf 918828891648401540) (lf 981863889644314640) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538661720085) (lf 9297969747952281223198) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704818709) (lf 1062939682818326564) (lf 5704818709) (lf 5704818709)) (node (lf 136905775456441) (lf 891802890870751254) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759301641) (lf 981880382318731310) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 7822257255745224917044) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 1125974681820758024) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 9076843009546522525732) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619609742) (lf 7379517363785671557136) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1026937276964864197) (lf 9372062995410194464846) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845)) (lf 3326247))) (node (node (node (lf 891803995215036551) (lf 3408241) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12684992677) (lf 7822230220953321111580) (lf 12684992677) (lf 12684992677)) (node (lf 1504253957890424846) (lf 17247158292) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 13577380161132188794928) (lf 108856348950548) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9961593097067841052682) (lf 783712101566103580) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633159703) (lf 9371783745845017919518) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577667287) (lf 891820489163980868) (lf 16577667287) (lf 16577667287)) (node (lf 13946306041455445885018) (lf 1062958370958917654) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 50029725442059) (lf 954865381221621818) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325179) (lf 9298122882434240004148) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 7305793433487435923464) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 9224434977634488516646) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 6862891440528599253016) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278150) (lf 725156514947497992) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500509225) (lf 9076689873965052117004) (lf 66527500509225) (lf 66527500509225)) (lf 3326259))) (node (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433767) (lf 9150422815860589019164) (lf 1433767) (lf 1433767)) (node (lf 7583965261) (lf 141303753916436) (lf 7583965261) (lf 7583965261)) (node (lf 204517484953652) (lf 1107975676205760532) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 44533509398537) (lf 819741998096760862) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639129) (lf 7527082322370501181480) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 1157560359734657128) (lf 16711885015) (lf 16711885015)) (node (lf 8389615709) (lf 8707610884998695272474) (lf 8389615709) (lf 8389615709))) (node (node (lf 981886983952629915) (lf 1117009263874179139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564861) (lf 9150566945342316298294) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 9224011624975863758860) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 9224480049914646020200) (lf 3293461) (lf 3293461))) (node (node (lf 96218610196615) (lf 7379481339386699038744) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 1157554855733985288) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 1107963581577723918) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 6715371534432717832222) (lf 11879702673) (lf 11879702673)) (node (lf 14430150803) (lf 738678859909857306) (lf 14430150803) (lf 14430150803)) (node (lf 136905775308983) (lf 1126008766681628692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1243022086335823893) (lf 810742495423397932) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16845889723) (lf 9372062974519473537064) (lf 16845889723) (lf 16845889723)) (node (lf 1827035) (lf 639585915219591176) (lf 1827035) (lf 1827035)) (node (lf 17114816759) (lf 9224480007033692536858) (lf 17114816759) (lf 17114816759))) (node (node (lf 990895282853224588) (lf 5829873768000938803216) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 565315) (lf 9298140900131284402234) (lf 565315) (lf 565315)) (node (lf 2105561) (lf 1044912086343401484) (lf 2105561) (lf 2105561)) (lf 3440925)) (node (node (lf 89464347826477860678565896) (lf 7822338305145354944536) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14698537165) (lf 891801246301208588) (lf 14698537165) (lf 14698537165)) (node (lf 13429788191944845393964) (lf 8707556835206096961550) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539279)))) (node (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 12550791341) (lf 8043537106642709839900) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 891801246435426318) (lf 14832738445) (lf 14832738445)) (node (lf 17114652879) (lf 8560181040999756775438) (lf 17114652879) (lf 17114652879))) (node (node (lf 1171471) (lf 702645109250031640) (lf 1171471) (lf 1171471)) (node (lf 103366442524836) (lf 8043600158137004769310) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960776315076) (lf 882796797234806822) (lf 120960776315076) (lf 120960776315076)) (node (lf 1153058409375531192) (lf 1125990074983677974) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 84628054252200188107210760) (lf 918833285130903604) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 9150485879449511854132) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 1044909887320145928) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 8043618164838932889616) (lf 270361) (lf 270361)) (node (lf 1026937276964839556) (lf 9372081014206750490710) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257863) (lf 7305658327697637818380) (lf 15638257863) (lf 15638257863)) (lf 3522857))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906349229) (lf 6863008536317934354460) (lf 15906349229) (lf 15906349229)) (node (lf 14966972615) (lf 91270269943828) (lf 14966972615) (lf 14966972615)) (node (lf 16175145169) (lf 738675003700232212) (lf 16175145169) (lf 16175145169))) (node (node (lf 113811198713999) (lf 900805692213452828) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 8043699237328807100446) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101254) (lf 1126007669787672644) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140467) (lf 1108013059601661974) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 50031738740763) (lf 1135009369000796218) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 8043618185729653817398) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 8707908112678497615880) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 9076689904751377694788) (lf 3211535) (lf 3211535))) (node (node (lf 810742502202318980) (lf 9371648634557661675544) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535120453701) (lf 88519813005320) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608430249) (lf 9224416948942327840780) (lf 128108608430249) (lf 128108608430249)) (lf 3440961))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226791) (lf 7822338307344378200092) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 141298250317846) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 1044926379994693652) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849072136) (lf 954849988058832926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 7896026211044618059816) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 1126029660020228204) (lf 14564368537) (lf 14564368537)) (node (lf 8389500989) (lf 8560172040397571784730) (lf 8389500989) (lf 8389500989))) (node (node (lf 15944730714125) (lf 1135024762163740739) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 9298276005921082507318) (lf 2105535) (lf 2105535)) (node (lf 1056849) (lf 747674506507747340) (lf 1056849) (lf 1056849)) (lf 3293463)) (node (node (lf 1035923583082487942) (lf 7896017195049270280216) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906183) (lf 725157614727577612) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 747675606019391502) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 9887797112474236461066) (lf 3506559) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174686381) (lf 8043537107742221467678) (lf 16174686381) (lf 16174686381)) (node (lf 16309248215) (lf 891801247240732698) (lf 16309248215) (lf 16309248215)) (node (lf 9372063017957968363734) (lf 1126029657402867732) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30238650343447) (lf 927836086473351212) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 16846119067) (lf 7231763262812585050120) (lf 16846119067) (lf 16846119067)) (node (lf 1056893) (lf 8707610890496253411364) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915351) (lf 7822122127965194256400) (lf 52228882915351) (lf 52228882915351)) (node (lf 11953868503918762827842) (lf 8855365006862502707272) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9445732885817342951584) (lf 6051225687487578062860) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490079)) (node (node (lf 128104447402149) (lf 6420178592157042720796) (lf 128104447402149) (lf 128104447402149)) (node (lf 1786062) (lf 1062938032141598732) (lf 1786062) (lf 1786062)) (node (lf 139104396091597) (lf 7305649321597894688782) (lf 139104396091597) (lf 139104396091597)) (lf 3424599)))) (node (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1157552657113350158) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654084739278) (lf 9076842997451894620174) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 25840603766799) (lf 900803493190197272) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 7527109338470707314718) (lf 103366442524836) (lf 103366442524836)) (node (lf 65427317907527) (lf 1044926383820439590) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979451) (lf 1062940778772611094) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118759605141657) (lf 1116991671687995444) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228309023) (lf 7822347327737772490804) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 8707556831907562078216) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 8560181054193896308774) (lf 3449251) (lf 3449251))) (node (node (lf 1319065) (lf 9298059812248247402512) (lf 1319065) (lf 1319065)) (node (lf 12027664488512367419458) (lf 9372081028500401651824) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1892519) (lf 9224119711366920847372) (lf 1892519) (lf 1892519)) (lf 3522861))) (node (node (node (lf 1188989886728896521) (lf 3277173) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1433647) (lf 9371765730346996776988) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 107760797122580) (lf 14966972559) (lf 14966972559)) (node (lf 2056435) (lf 1044919782924828692) (lf 2056435) (lf 2056435))) (node (node (lf 927837190414786694) (lf 963856087936163868) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825655833) (lf 8043744273325080887326) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 1157554859894734918) (lf 5973401625) (lf 5973401625)) (node (lf 140204578660539) (lf 7305649328194964455450) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10404369013426366930954) (lf 1117002666804314179) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516153) (lf 9150485880549023481910) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 639588114377064460) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 9224416979728653418564) (lf 3375377) (lf 3375377))) (node (node (lf 1026919682631049348) (lf 7379409281792660979736) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 738678858701897736) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 78066802130958) (lf 128108474212521) (lf 128108474212521)) (lf 3547567))) (node (node (node (lf 7379454317793767399558) (lf 3342715) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288703017) (lf 8043744272225569259548) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 108862456250390) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 891820483057057812) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674638256168252850316) (lf 1116979577060089886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 7379535391378320605224) (lf 1531963) (lf 1531963)) (node (lf 9150562459341049888920) (lf 6051162634893771505672) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153060609606779068) (lf 8560181047596826542106) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51129237069837) (lf 1135043453861691459) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 8855337977568157040698) (lf 2105533) (lf 2105533)) (node (lf 1827025) (lf 1062926485121302540) (lf 1827025) (lf 1827025)) (lf 3473689)) (node (node (lf 26940786663461) (lf 7600878297068635340824) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 88520081457164) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930564993069) (lf 1062927584632946702) (lf 59930564993069) (lf 59930564993069)) (lf 3490121))) (node (node (node (lf 112710479126669) (lf 783705504496336912) (lf 112710479126669) (lf 112710479126669)) (node (lf 168229171806260) (lf 7379481342685233922078) (lf 168229171806260) (lf 168229171806260)) (node (lf 133055538446548) (lf 1062938033081122842) (lf 133055538446548) (lf 133055538446548)) (node (lf 9372063017957162926262) (lf 882790193923571734) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1252030385236410391) (lf 1116987273641484332) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094009373) (lf 9297996778346138517550) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 9076437670186895654920) (lf 6241869901) (lf 6241869901)) (node (lf 2105597) (lf 8560172045895129923620) (lf 2105597) (lf 2105597))) (node (node (lf 34636696838159) (lf 7895918111459421437968) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246274) (lf 9372026963314640552008) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1990885) (lf 8559982881516640485388) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 128105521160359) (lf 7379409283991684235292) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 88520215658510) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 9224110705267177717774) (lf 139104127590573) (lf 139104127590573)) (lf 3318163)))) (node (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 8043564128240474112028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1504253957957607494) (lf 1107974028549603342) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 139653413453998) (lf 84664140349460) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 43432789794827) (lf 1134990677303123992) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691307031) (lf 8043618172535514284062) (lf 3691307031) (lf 3691307031)) (node (lf 12617996333166656798742) (lf 1157560355305472038) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 69827243630683) (lf 1062957271447273494) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 17044376608779) (lf 954863182198366262) (lf 17044376608779) (lf 17044376608779)) (node (lf 8523341855) (lf 9150539922645040398388) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 9076536749378697986056) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 8707908129171172032550) (lf 3178761) (lf 3178761))) (node (node (lf 1315079681447624741) (lf 6198808653873847435288) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 88520216551438) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 9076680866765797359628) (lf 1908841) (lf 1908841)) (lf 3162419))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 1450159) (lf 7822257242551085383708) (lf 1450159) (lf 1450159)) (node (lf 5436465225) (lf 141302814277652) (lf 5436465225) (lf 5436465225)) (node (lf 8389304373) (lf 882795691481792532) (lf 8389304373) (lf 8389304373))) (node (node (lf 9346855575561) (lf 1144000075715338268) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 9298140884738121613342) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 1126008769299300422) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 9224110711864247484442) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 102815008776339) (lf 963883575726948419) (lf 102815008776339) (lf 102815008776339)) (node (lf 499761) (lf 9150512902146787754038) (lf 499761) (lf 499761)) (node (lf 17114587295) (lf 7305550241306580729868) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 9224416980828165046342) (lf 3490065) (lf 3490065))) (node (node (lf 161631296618535) (lf 7379454317788934766616) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485877828) (lf 891801246032773128) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 882783596853755918) (lf 136904835670185) (lf 136904835670185)) (lf 3260741))) (node (node (node (lf 1812062219) (lf 3441021) (lf 1812062219) (lf 1812062219)) (node (lf 7583703081) (lf 9150566931048665137180) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 141303082745878) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672231) (lf 1126007667169984532) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29139004497941) (lf 900812289283219496) (lf 29139004497941) (lf 29139004497941)) (node (lf 8254873627) (lf 9371846801737359360040) (lf 8254873627) (lf 8254873627)) (node (lf 1810651) (lf 8559919828922833928200) (lf 1810651) (lf 1810651)) (node (lf 14093889002893577470046) (lf 8707908122574102265882) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 846764701413228684) (lf 6641512492847125954576) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1450145) (lf 8043735281518988918842) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 738667307118805004) (lf 1810641) (lf 1810641)) (lf 3244315)) (node (node (lf 57727649128487) (lf 7822320290746845429784) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 747686058225090572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 6125012664882062114830) (lf 68726792233005) (lf 68726792233005)) (lf 3490125))) (node (node (node (lf 112711552835717) (lf 918813493921603600) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 133055538446482) (lf 747687708901818404) (lf 133055538446482) (lf 133055538446482)) (node (lf 8121147481) (lf 1107970178647539734) (lf 8121147481) (lf 8121147481))) (node (node (lf 1253401) (lf 819750794189783086) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 7822239241346715402292) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 882780298318872584) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 8560181053094384680996) (lf 3187075) (lf 3187075))) (node (node (lf 855771900802187406) (lf 7379481334988652527632) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111478853765) (lf 9372081008709192351820) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 6125057699778824273932) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 128104447385737) (lf 7895918118056491204636) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 725164211931660302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399366828) (lf 8707610878401625505806) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3473761))))) (node (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 9371657643955939688476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906480325) (lf 882794047180668942) (lf 15906480325) (lf 15906480325)) (node (lf 17114734799) (lf 8707745986390446866446) (lf 17114734799) (lf 17114734799))) (node (node (lf 918828892453732493) (lf 1080943082922860560) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074917) (lf 6863008537417445982238) (lf 4094074917) (lf 4094074917)) (node (lf 12544200349672429617172) (lf 1107975679092113444) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1153058410315186360) (lf 1044925280483049494) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 48929945346057) (lf 1135002771931029550) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 8043618184630142189620) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 693629111150755848) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 9224416962136467374116) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 7896026197850478526480) (lf 1318945) (lf 1318945)) (node (lf 954875284611965060) (lf 9372081009808703979598) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1062977070777794724) (lf 9076536751577721241612) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424553))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 8043591149838238384156) (lf 11611185293) (lf 11611185293)) (node (lf 14027448519) (lf 88521021014036) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161131920359472) (lf 127550328324116) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 9961593105863934074890) (lf 810733699330375708) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 135802102669479) (lf 7600959365160463040542) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038151) (lf 891820487016497220) (lf 14967038151) (lf 14967038151)) (node (lf 13946306041455445884986) (lf 1107994367903711254) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 50031738724379) (lf 963872580610580538) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 9372026952319524274228) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 8707745983091911983112) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 9224480013630762303526) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 7379400274593406222360) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789254) (lf 1157502079175065608) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621361844068098120) (lf 9224263826554996965388) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564847) (lf 9297996768450533867548) (lf 1564847) (lf 1564847)) (node (lf 5436448785) (lf 137449758998548) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 1125990074983677972) (lf 2023543) (lf 2023543))) (node (node (lf 82208726765350394861289480) (lf 837756396606275614) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 7822230227550390878248) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 1126027460996972648) (lf 14564384921) (lf 14564384921)) (node (lf 8389615677) (lf 9076545766473557393434) (lf 8389615677) (lf 8389615677))) (node (node (lf 981886983818403986) (lf 1135023662652096579) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 9298140897932261146678) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 76967290503180) (lf 761937) (lf 761937)) (lf 3326229)) (node (node (lf 127005338443943) (lf 6715425574329711493144) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125765) (lf 1107974028146950152) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579047833768) (lf 1125977980355641358) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227975))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 6862945487022662680606) (lf 16174686383) (lf 16174686383)) (node (lf 16309248213) (lf 747686059164614682) (lf 16309248213) (lf 16309248213)) (node (lf 140204310421719) (lf 1062977062656868372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1243039678521868309) (lf 837764093187670060) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16845856923) (lf 9372080988917983051816) (lf 16845856923) (lf 16845856923)) (node (lf 14967070875) (lf 5682236760618164142088) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099733975230) (lf 7231871364596804927524) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 6641530507245635469328) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 9371927876426256826426) (lf 581699) (lf 581699)) (node (lf 1777825) (lf 1062926485121318924) (lf 1777825) (lf 1777825)) (lf 3473693)) (node (node (lf 97318121824421) (lf 9372080980121890029592) (lf 97318121824421) (lf 97318121824421)) (node (lf 14631420108) (lf 1157533965281181708) (lf 14631420108) (lf 14631420108)) (node (lf 139104396091621) (lf 9224065669270903930894) (lf 139104396091621) (lf 139104396091621)) (lf 3391829)))) (node (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 1425580) (lf 6641602571436743295004) (lf 1425580) (lf 1425580)) (node (lf 15906480269) (lf 891790800202547214) (lf 15906480269) (lf 15906480269)) (node (lf 17114652847) (lf 8707754993589701623822) (lf 17114652847) (lf 17114652847))) (node (node (lf 17043571204107) (lf 711652308504789016) (lf 17043571204107) (lf 17043571204107)) (node (lf 12617973941) (lf 9150404802561591132190) (lf 12617973941) (lf 12617973941)) (node (lf 1761367) (lf 1157532867514368038) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 882796790993436694) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107194376) (lf 954862082686738484) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 9298059832039456702516) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 6125012661583527231496) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 8707745999584586399782) (lf 3326211) (lf 3326211))) (node (node (lf 270353) (lf 7822320286348798918672) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 9372081016405773746266) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8560036924712169029644) (lf 15638257831) (lf 15638257831)) (lf 3391789))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218125) (lf 7379517370382741323804) (lf 15906218125) (lf 15906218125)) (node (lf 1695943) (lf 141298384551956) (lf 1695943) (lf 1695943)) (node (lf 9445818463007429755056) (lf 747682203089190932) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 113811198828687) (lf 918820090991370268) (lf 113811198828687) (lf 113811198828687)) (node (lf 135252682408119) (lf 7896134291938117009438) (lf 135252682408119) (lf 135252682408119)) (node (lf 1777753) (lf 1044943976006484038) (lf 1777753) (lf 1777753)) (node (lf 139105067229371) (lf 1126035154961088534) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 50031738707979) (lf 927851479636181059) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325167) (lf 9150422830154240180278) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 9076861008551869251592) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 9224263857341322543172) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682631073957) (lf 6198817661073102192664) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 48933166964805) (lf 141296371138568) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388489) (lf 9076861010750892507148) (lf 132506789388489) (lf 132506789388489)) (lf 3473729))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 8043699236229295472668) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 91270269943830) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 1062940778772611092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849055752) (lf 963857187447791646) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 8855256902879259574312) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 1157562559697469558) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 8707745992987516633114) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025429) (lf 1117012562409111619) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548473) (lf 9372062982216054931510) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 882782497342128140) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326231)) (node (node (lf 1035927981128999046) (lf 9150395792063801491480) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119310502125705) (lf 1157503178955145228) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930667) (lf 882783596853772302) (lf 68727060930667) (lf 68727060930667)) (lf 3375433))) (node (node (node (lf 9887797121270329483274) (lf 3539327) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686377) (lf 6862963501421172195358) (lf 16174686377) (lf 16174686377)) (node (lf 14698602643) (lf 1157533966220705818) (lf 14698602643) (lf 14698602643)) (node (lf 9372063017957968363702) (lf 1126035154961088532) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47830836387863) (lf 954857684640227372) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 9372026947921477763116) (lf 4094124061) (lf 4094124061)) (node (lf 16846119067) (lf 7305550239107557474312) (lf 16846119067) (lf 16846119067)) (node (lf 1056889) (lf 9076545771971115532324) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870927) (lf 8043483056850111528976) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953868503918762827842) (lf 8855392028460266979400) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 876611) (lf 6125012663782550487052) (lf 876611) (lf 876611)) (lf 3178789)) (node (node (lf 97318121824393) (lf 6641539521041959993372) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 1157554856002420748) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 8560027918612425900046) (lf 139104396091565) (lf 139104396091565)) (lf 3473751)))) (node (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 9297933718055750565916) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629901) (lf 1062927584633036814) (lf 130306960629901) (lf 130306960629901)) (node (lf 139654084739246) (lf 9076861011850404134926) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 43432789811215) (lf 927825091357073432) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 7600896314765679738910) (lf 1499191) (lf 1499191)) (node (lf 65427317907479) (lf 1157552658723962918) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732002907) (lf 1125991174495322134) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 972878685320454280) (lf 1135006070465912884) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341879) (lf 9150512901047276126260) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 6125057697579801018376) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 8707755006783841157158) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 9150548910053085855760) (lf 1319057) (lf 1319057)) (node (lf 1468216364308684866) (lf 9372081032898448162936) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16577781959) (lf 7305793435686459179020) (lf 16577781959) (lf 16577781959)) (lf 3359023))) (node (node (node (lf 1188989886728962057) (lf 3309941) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1360121175547961358) (lf 7379535384781250838556) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1695887) (lf 108862456250388) (lf 1695887) (lf 1695887)) (node (lf 8389599317) (lf 1062934181702746132) (lf 8389599317) (lf 8389599317))) (node (node (lf 927837191354318991) (lf 981870486714081308) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639543) (lf 9150548917749667250206) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 1107994370789785670) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663513306) (lf 8560027925209495666714) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 10404369013426501148682) (lf 1135017065582231619) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516145) (lf 9371846809433940754486) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 6051171644292049518604) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 9076861041537218084932) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 8043492068447412797464) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 747686057956655112) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 693632409685622798) (lf 136905372803273) (lf 136905372803273)) (lf 3178821))) (node (node (node (lf 7379454317793767399556) (lf 3375485) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288702993) (lf 9298122869240100470812) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 141300532297750) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 1044942872669356052) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674638256168252850312) (lf 1134993975838007326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124059) (lf 8043618178033072422952) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 8707755000186771390490) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569877) (lf 1144050653250650179) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515697) (lf 9150485882748046737466) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 1107962482066096140) (lf 2105567) (lf 2105567)) (lf 3490073)) (node (node (lf 31338833174565) (lf 9371765728147973521432) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 725164211797442572) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 1107963581577740302) (lf 68727060930637) (lf 68727060930637)) (lf 3539273))) (node (node (node (lf 112711552868493) (lf 810727102260609040) (lf 112711552868493) (lf 112711552868493)) (node (lf 20535754804) (lf 8043564129339985739806) (lf 20535754804) (lf 20535754804)) (node (lf 119861130461330) (lf 1107974029354909722) (lf 119861130461330) (lf 119861130461330)) (node (lf 9372058511608756486326) (lf 891797393312530454) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1252047977422454807) (lf 1135001672419401772) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107757) (lf 9371783754641110941742) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 9224011622776840503304) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 8707745998485074772004) (lf 2105593) (lf 2105593))) (node (node (lf 52228882882575) (lf 8043492064049366286352) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 9372062992111659581512) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 8707556834106585333772) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 128104447402121) (lf 7526983236581629083676) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285802504260) (lf 141296773791758) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 130307497500845) (lf 7231871352502177021966) (lf 130307497500845) (lf 130307497500845)) (lf 3375457)))) (node (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 11879686309) (lf 6715425576528734748700) (lf 11879686309) (lf 11879686309)) (node (lf 12322848423588720590862) (lf 1157560353694859278) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974385) (lf 90162369576980) (lf 1974385) (lf 1974385))) (node (node (lf 43433863536651) (lf 1143997876692082712) (lf 43433863536651) (lf 43433863536651)) (node (lf 7986405415) (lf 8855274911780210950174) (lf 7986405415) (lf 7986405415)) (node (lf 12618104422856315822102) (lf 1125991177113255974) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69827243630651) (lf 1107993268392067094) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 32437673631771) (lf 1116992771199623222) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 9298113875234985246772) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 8560036922513145774088) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 9076843010646034153510) (lf 3211529) (lf 3211529))) (node (node (lf 160531650773029) (lf 6346382606463792283672) (lf 160531650773029) (lf 160531650773029)) (node (lf 113812943986823) (lf 10805583892) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 9224254819355742208012) (lf 66528037642313) (lf 66528037642313)) (lf 3195187))) (node (node (node (lf 92919001325703) (lf 3277175) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702695) (lf 7896044218846057807900) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 129753177489428) (lf 7583965263) (lf 7583965263)) (node (lf 204517485248596) (lf 891802890870751252) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 26939175854089) (lf 756691603313459230) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 9371927861033094037534) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1157562556476244038) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303523002) (lf 7231871359099246788634) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 120409073901723) (lf 1080977167783411779) (lf 120409073901723) (lf 120409073901723)) (node (lf 466993) (lf 9371900852629469298742) (lf 466993) (lf 466993)) (node (lf 778333) (lf 8559928838321111941132) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 9076861042636729712710) (lf 3522833) (lf 3522833))) (node (node (lf 161631833489447) (lf 7895963151853741735960) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135164195684672269221896) (lf 1157533965012746248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052579048063176) (lf 891790796242714638) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 9298140883638609985564) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 141303753916438) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 1044943972181000212) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46731190542357) (lf 1080956277062393896) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107355) (lf 9298239969427482083368) (lf 12685107355) (lf 12685107355)) (node (lf 16846135515) (lf 8707493781512778776584) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634616894) (lf 9224416956638909235226) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990879889489084556) (lf 7379382255796850196496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105521) (lf 8043744288718243676218) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 747674506507763724) (lf 2105565) (lf 2105565)) (lf 3277083)) (node (node (lf 57727112241161) (lf 7896107267041817853976) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 1157516373094875148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788193594314408012) (lf 7231817309306648477710) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3359055))) (node (node (node (lf 112711552966797) (lf 927820693310562320) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557072917) (lf 7822230222052832739358) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 882795697723179044) (lf 1744981) (lf 1744981)) (node (lf 8121147449) (lf 1125984577425457174) (lf 8121147449) (lf 8121147449))) (node (node (lf 13745439023113) (lf 918829986596020270) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 7896026217641687826484) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 891787497707831304) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 8707755005684329529380) (lf 3195139) (lf 3195139))) (node (node (lf 999887088878043278) (lf 7379508356586416799760) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 125908377247941) (lf 9150539936938691559502) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 7231862344203410636812) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 128105521160329) (lf 8043492070646436053020) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432133) (lf 738678859104550926) (lf 14027432133) (lf 14027432133)) (node (lf 1080994217999302828) (lf 9076545759876487626766) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p31570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172239bc3690919056637986f7169e2cfc4eb82bf031a05e459b84bb0df22d2c2248bc515a6017c03f8077146a262c12f90470e6e1ce439d87130e2a1c5c3b187530f5e1ff40ac810c95a72f1437986f7169e1bd45a8863916062cfc4eb82bf0df22d2c0bc8b370b3e12ec22490430ad2157c1af8355083208cc1b48199034a0f1456987d704ba079481dc71b0f192f163798b3f13ae05e459b8027005641044c54b3f8aca0d841ad8114952307f40d8417982f2009c2b286f30df22d2c37a8b5115222ce42eb904306c20d6c620811913ae03fc62e4a918de615942af903b167e1bd43798b510dee18dc5a74719848a07420bcd0430de61bdc5a786f916961bd45a8835f06b6412c2ce85a115a605e45e2820b0bb22bac0d2903c82f31bcc37c8b4b0dee2d3c82585a115a61bd45a886e9209a012c02489d71316063422681791672175c548805f019e1cf438c882d0c492a4637986f916961bd45a885d720862fbc0338a9082f31bcc37c8b4b0dee2d3c82585a115a601244c5804b13ae413c82690430ad2157c0bc903b08312a468168a3482f31bcc37c8b4b089a1bdc5a784bf031a1bd45a8805f019e1cdc39c873b0e261c5438b87630f1e1d4c3d787fd021a056451a807f15d6176417b821a82b31bd43798b510dd2155c1b0834d0a0a0be42a78159068605e408d81811521412e81c904b2091411e02f80771316063c82350519ec61f0a827c2bd057e2b4c02589d6a09b097412f8ad30092262a825d0430de61be45a586f516a20ddc59c85d7178a0f6466050498aca157c2465047889a033a821c6f30dee2d3c37a8b510aca157c82185810c6e2cfe2468b3ea08b097c226862890b3216c42c50438dea1bcc37b8b4f16a20d6c1aa863916063e5414a50418ad20d841af807701b140fe3bb87bf8fea1efa81ec639160540ee1bb90398dea1bcc5a886f7169e18dc59f50378e361d6281ac1a505153116622867b187940ce1b890318ae21edc817c84d100940b62af836106aa0592815c355069a3e9417450298b221852813c593075140963bd871d909a1c727d5c7851f560e62811c29d0e01408606d800aa03f0a240d1501d8de614e42b6501b8b721a3280cc269034a080250bd01905e20bb450b501994220bdc52344b38dde12cc28c854ea01b115c8064ffd9ffa056a80bc6f30c2d40560c98160a0270a7475f50118a9e1b7c43287f6a01f0c140c9813902c140361bb83dea0170a746c5500588a214b4802856d07ca13241c6462f8df211743175009838a08025f1cbe117c60d8a803c6f90c5d401628385090719400e6158c2906c51eae3d583429feb163c0e846759fea0d0a338c6710aee19d2800c71b10053e460e182aa8e933e443a44fff8e2a21127fec54f0ec6216c3fc4ffb90b61e3a7fcc1930a2a01fc0b147e790b61f9a3ffc7190ffe153a7fbc2f70a02177410e83fd0f261f7640087dc9feb1ea4432c86710c93fce42787489fe3082401183e08ebb20f43ae4fef8afa0e2a7f6c5bd0d193fae1348303034a2f6e5ed8bd906c53fa60d28fe786060a327f2c57b0af104460ca811082fb06440be4fe386ee0f8a7f0cc2d185e0d8a7efc191032a26ba7eec5950af13f6e0ca81169fb30644191817c9faf02a47e887c69fab164c2bc4fcb85f23f2a7e9c5910af11dfe054877f1fa320f439746e38dd6148c3714fcf8dca164433b4fcd8dd61b8a7e5c6ed0a0a0d0c0ad87ab1f93216c3b14fc78de2189c7e2c343105220ac3d74fc3907a21427e0c22701011fae43387ea8fbf219c3ef4817909a205a3bec77d03793efe40385709f7b12ac3394fbb8f021d2e410874a9f73003420c4adb8ad20d841af807701a92b6637a86f31f721a6434f86a3171d2b5637c86f715b62b542cf8ad89f1718cc7c54fb98dea1bcc7dbcfb716ce1a5e34b8b6a9f6f1a743488b648f431e841cb4fb58fea1f2a7d9c01901653ec67bb877a9f5f1c0c3ae47118e221e127d6c78507363eae38887cc8eb705a409b80a90eb61cb6427872c9f5313a435b4bc983a6077c0ed8bc919123e9e00781b08e031c040e04fa58dea1bcc2748fa38c6a1ada7c2c29f1f0a3dea7d0c3670df21bdc2df85c10756074c1cb81bd0f431f2c3fa87828e131e8438487078e0e000a7cfc01100152d2637c86f70b4616945a44f9d86ea1bf63db86fd0df71bec0014f9b8f6e21343ce47798e221de27ccc01508120e327cbc05b1eb13e5637c86f51f293d6e0018f5b03451d064268740826b016c0a681349f2b08a42fe477d8ae21df442788069f27101c2fd4f91909e1e7a7c7c29f1edb15c47b6827a9f1b00540054f8b8dee1bcc1ad834d055619ba380c77d0e021e7c13d4f89829a03aa7c3c2751f0b07047c1cf4b0f3d3e063cf8f7f8e021df40df4f7d853a317a7bdc29f04f5202e40585709ef31e747bbc84d0edd3dd67b98f6d0ae13dce14082788e4b21343924f7185063dbe2b882791edb202c7b5c8210f411c0e41e87029ed300f406b4f6781a2006405a4b858c9a2e127b2c70300053d8e42687b69ec31bdc37984ab0cd93d7e0e08f519ea21df2386c571101a1c2e386870b00053d760018f5b8ede213437d4f59829a01c27abc01900153d561cd8f538f8a3d4638086ff8dfe000a7a7c8071e9b213c3e247058e0a202640485709e97213c3be4f498df21bcc7a3c2450c2d) (ReplayFast.packedGroup 6 0x17c57389e7057a063425f8b3f20922e2c5d08af100e6298c06f8845021e0bcc3ab8b2910021e3c3c5819903c92e8637986f516fa2c9c37c82150bb6180465587d318812cfe37a86f30dee2e5c25f805f0aca157c03b807515e2298c17a8bb9108b037c27f87628a93009c37a86f30dee2e5c59383610ad215942af835f0a92151c226844513322df406a8049008e01dc03a805f15ce279c5788a63057a0bd43b180df177120a601e825d164e1bd437986e906c215a42b2835f07ba20a4313844d088a26645be840901a920a601e825d004e1bd437986f7172e0d6c1aa8829105e20ac3da878d108a279c0258ae7057a07940cc8aeb987a0a541448b28908b1d544248ba119621bd437986f7172e1ba42b28557057e12fc3408aeb0219097659386f50de6097412f8ae7009226623e9c6f50de615942af8369090a2ee225dc5bf0afa01021cfc1fd00831bd437986f7172e15942af835b06aa0a54246803f965218ec5c5403d8dea1bcc5bc802706c2155c1a6818515822cfc4f3803f182a00f462c403f8de61bd459f89e716f2009c37c86f70b8e07f402086f50de60d6c1aa8295007e2ca2020c6f30dea2cfc4f38557069a0d840c28ac116f2009c626803d180100fe37a86f30aae0d341b0818515820a246128bf7007b05dc3e940398dea1bcc37b8b97164e1ba41b085650aae0d340208b790892167c25d839f004e00740c28ac1007a30546588c5902ee1f4c4f38039007e2664573825f057a189c414882b10922bac34047d383121bd437986f7172e12ec593859f08921ba42b2855f0aae0afc0778b8d095a191c34088451092212c423882b10021fec3e987570a9e0f14087848306d22ee62468b8a807b1bd43798557069a0d841cf81851582062400e8027164e1bdc5cb804116f2167c22486f90dd200f42e38999007e097c4f386270dea1bcc37b8b97057e12ec593859f08921ba42b28557105220b4415880110921d543ea8681021a0f0c575c647093241a21cfcb270dea1bcc37b8b9700822de42cf83610ad215941af835b01ae266408b89e700562f0c37c86f72012171a020c6f90dea1bcc2b485651ed22664575841b073e01041f085891772405a020caeb073e2c9c37986f51ed22664226825f031e1bdc5cb86e906c215942ab834d004e010c020818515ce279c56085a1057a12fc3138829105621243aa8681021a191c8354bb9846a3da437c86f70ad215941af835b07c20f7c2be85c1038a08048399075177e3e845dc80bd17bd2efe5df80bd17cd41d6002822708120212839cc111f423012826c5890c292bae37a86f3170e41cc7b4899906c215942ab835b069a045c0c289e71582025c5d5802915ce2bac2d6904ca0e72c9c21f86f30dea3da44cc825f031e1bdc5cb86e906c2155c1a68027008606145738ac10b42025c31380cd20e320b4837c8010e793da61b0856906be3da201ec6f90dee0d842b4835f01ae00f401d85c6a0db097c22680caa0d703bc834c4ad1719419e37b86f30b1619b2524c6f50de60d6c1a68a48966f2cdc5735065801a002a831c2bd057e2b9c02589e694930abc5245061842a0222524ca4916a133062c5857896eb16b42bc4b0396ea2de2577c6f90dea2bbc5814b67964e1bd437985d900ca298a524c6f50de633045248b8c8ed320043b44a618df21bdc2c685c0949303c462f4a0796ce2984524812d140d416e21783ec96cf416c552812116cd2fae5f58c73029a30f282fc42f07d141761bb84189f8b3f14314505b824e047c55f50598b2618525f7cc97053e3312577c60115de2fba82bc585071541560c6850501ba2b823c4c82b0f111d8e0c687628f5b0d0c08687ad0ea7211c3a94b938f5a0d0a593c35b06aa0a3c37c86f3164e1bd437986f9172a1bdc31c8b92a0a715f42df504f851e06d2804c6f90dee1bcc1af835b0b1216fc2bf90090c2d413637c86f30c29412e0c6810f019e411e3a988470e71410e4258f7d90021d5a5bac5a31ef92b8617c815a95bb1be43798add0b3e2b8256ec6f90de62b745ba4b378b422cda820c76b0fed40f62a790398ea6211c3fd47178e2e1cea3b5c8670ed51d8e087876302b53fc632a879f1077213c41d4bc585ba3db2577c6f90dea1bcc5778bc517292b862d28ae095bb168456e4f7d805a2f0a660c6f70dea1bcc5cb864d17192f162ed8af095df1be43798aee96f73df464e4aef8bae17745774b4f85d2084a5a5c375167340fc0d0471b8e361cfa59bc02917850e4e1c98b139e9e15c2581c6f30dee2dec37a8b7d06b60d5431c828f16252bae2b4856506be0d6c0218ff095a70a7c7d28cce93af40c41ba4805900a15c24c5d03f033d1d8e3b1885b0ea1209e38b88288f1f0d6c1aa82948b93003411945c78b9215cc2e3471590921c4e41587d284b3004c00541798076002a0acc6f90dee1bd437986e90aca157c5a88b4b169e05e459b84490976167c81c815915d609642ec8629104e1c543e887130e6f1cdc1e247138e26017c3798b3f13ae05e459b856906c20d7c013802b01b2262a389c6f30df22d2c0bc8b3708921bdc5a7859f0dea2d440ac8aeb0bb21ba412c8629104a1c4c3c7863916060bdc1ad8355043a28d60cc829482b31bcc37c8b4b0dee2d3c0bc8b370b3e410c37a8b5106b60d5431c8b0302b22ce42eb8cc1052a1be437b81ab034a)) (q (ReplayFast.packedGroup 6 0x1a4c59840398d421a6c01c473b8b961df2381c097013229da374cf4f072d015e0b480a900061c0c397405580ae001402a46278316037c15d810e80f7043c1e1807b0eb11526015825700ca412a25dc26b01a912ce230827101ad11ae18586d6873f115c284856c86fb1bc431342c58dea0b3434441658326059212ec2f90d9d05de162804082af16041c44119898614cc228856c822f153c820817a811712dc1b583be8097062c17a806502b501160018faf0261010e15f84bf0a9e40e40854041898e045201cc6f50de6159401c855f091a010a01cc0390dea1bcc37b8b9706c215a42b2855f06be0d6c1aa8011002a005c0b280d9052a046453189991652279c06e8baf0c7600ac5c5837d16f100e637a86f306b60d54022800b051e012c01c403d9f5606fa01cc6f30dea0d841ad80390aca006408b89e7003e010401e859d0dee2e5c2ab834d05562d4404580f1171a12b42c58f8a811712fc15f818d0dd2042c6288757053e20044258680808b010437a86f30dee2e5c1b0856506b60d5402283d90232279c0bb846b08ca419c5244045808215f437a86f30df21bdc1b0856506b60e2c2df858b08ca292408a89e680831bcc37a804100872e2c37b8045172d01060ab80410072023437a86f30dee2e5c59385690aca167c2d08b7915ce0f841bb837d00860124013825d16fa002c4cc8445031e033439f87b5100611942348b8d171e13d42594041964e1bd437986f7172e01045bc859f0072008425d80170016036c59386f50de61bdc5cb8b790b3e40ac63986f50de62dac16e8fa51991011e1218212808300e401083cb0082005c00580db0dea1bcc1b085650abe0d6c1aa811901160584147804713cd055e37a86f306b60d5461e828f00970a0c59440418dea1bcc37b8b97164e0d7c1ad820b15ce168425d403d8df21bdc2c683c920a500e601c803d02ae012c1e480408097055c01c803d0dea1bcc37b8b97164e15942af835f06b60d5414a84bb16521684573820b0796012c1cf848d13ce03845c5415780721bd437986f7172e2c9c5bc859f02ae12ee64186f50de60d6c1aa8aea82af1bdc01e80390df2163425d40798b063e5201fc2bd03c900e601e86f50de60d842b4835f06b60d5401c899901ae0354007815700f216141c48077209d00e601e803f02ae0d8401f800f017600e42b2835b022a013a0abc3cb00f31bd437986f7172e15942af848d171601161ad835502ad00fe01e86f50de61bdc5cb85650abe0d6c1aa804500be004c03c8b79007e022c1e4848d02ef2e2c0abc63b02ed022e37a86f30dee2e5c62285970c663d8201fc6f50de6017c03c8b7906c20d6c2b2811913ce02ec01e80390dee2e5c593855f007e298c06f8b8b091a0f240458b3680f31bcc37a836106b6159408c89e70dee2e5c593802b02ae1f4c5d740458de61bd41b0835b0aca04644f38199007a2c9c2af835502ca01e453180df01ba2e2c594848d0b0a0114032806715e22df40d2837715ce2984581404586d21bd437986f7172e2c9c1ad834d174e055c0148b7915ce0ddc7f58aee807b1bd437983610ad215942af835f06b60d5401e80d71332011408c816513ce298c03c80dd02ef0a3c594407997a62ebc05e8bf6808b1bd437983610aae0d340228185158101ce2048082808b1bd4379804514c6017c2b4835f06c200f406b89990dee2e5c593856506b604644f3807300f20da40ab8b7907c215f40bb802915ce16b40458bf71872025404b8fa11e9230ba0bbc03d0de61bd42b4835f06c2035c4cc804514c601e42b28b270dee2e5c02f835b0232279c1b4815716f20f842be80730df22eac5d78095012e022c57c8b870c2217020abc4bf089a097c0c7859f0056033c1e2873f00f71ed43eb40798de61bd41b0835b0aca04644f385690abe0f7c2468b79171600ac06f8bae80e700540098040808b00e437a86f3008a002c00a807b00f22e84578404586c2157c1aa80db02c100fe1b0855f06aa055a01ec0390dea1bcc37b8b97164e0d842b485650abe0d54013803d0b3a167c2d08b7915ce09741ee804b009201144f38999031a0afc25f844d007e033c825873d0e7e1cec40087b510561ec44018755021a01cc0458157a0420582045c6f50de60d6c1aa8a6301be03745c58b2906ee0a540d2808a80e71bd43798557069a0d840c28ac10dd2157c1aa8bcf02ca05d40bb8a630686055c2a7403f8de61bd459386f7172e00f42cf8b790b422b9c02489990096279c2b485650b3a0f7412e802706c2157c1aa805f00e600fc0b28a6300ca037457881a5165100fe02f8b27089a1bd437986f7172e279c25f82bf031a1ba40878757100220b4312902d14c62d9c0338af116fa06941bb803e80e7017c59386f30dea1bdc5cb803d0b3e2de42d08ae70096279c039839f8dea1bcc1ad8355052a30ac1408b2880e71bd437983610abe0d6c1aa8165052a011e53180dd165100f637a86f30dee2e5c01e9063007a097441483d90a921bcc37a80471332063c013807310021cf40678b3f105e1ed43c6878f073e2b9a59fcb270dd2189a3c7c1d300be1be437b86f50de615a42af835f06aa07940cc85890b8215ec20c823316fa01a45784073807a20a41ec854904ba2c9c374882d0c4d011e01e882907b2097401386f50de61bdc5cb83610ad20d7c06a8049008e) (ReplayFast.packedGroup 6 0x1a2a344c6f70d111a1e37b868682ff06440bf41838322060a373c6f30dcd1b5e37a86d68dab1bd436a46d38dea1b4a368c6f50da112ce0cb84b282ef06540bb473d8a1a403a39dc3071ff11cbe42387868dd30d0c2a790010f65192e3d483428ad30d0c3da87b28acb164c21c80210751157e0688084807b0d9c01e455790ce1e5a1cbc29704f50db616a835f842a08421adc3ed027e02e21aac22f04210d36121801f03a105661738212807305847a4803902c23e2a03ccf4d0f3d00e62b486f302c21be430a86170492106c7a486f7007230146498367069a036c27583eb02b216fc2bc83ab072e1f1c41e872f06aa18d403c8ca086ab08d41068149028e059c03f8bdf00b202a20acc5650aae15d40ac407986ce058437c86f70b7e01e41d586e8869b058437986f90c2e3d2401c8c93193a15a430a841b0dea036c27583eb07de0d541a68fa319410d561b387d318a10d361b387c30f8a213442787b7100e0d3403c820d0c950d3664b83670aea0d7c23d8c8f08fe0ec41b640798df21bd42fe8ae7193100e62b486f302c21be430a8617046a106c7a4835b069a0ab47d28079007205842b285571f4215d406d84eb02b312b423e40798de6058437c86170ad23e947a4834d06b60ab411a8079007332e465f829f09d600e416a870080f315a40ac857500f2123c06d8ac080f30d9c0b086f30df2185c11a861508363d24428839b0efe2fbc03c8ad282b30d542af81590de6058437c86170ad213ac1f580db041a2c9c0a341598de6058437c86150c2e15a47d284eb06ce3d241a6835b055a08d420d86f50bfa05646678cc9053e1e845a4873c82b31be437a85fd02c20d9c3798617046a3d243c281590e7633120acc34d06b60ab437b86f5053e05643248b450d262d323c2c36702c21bcc37c8617046a185420d8f4910a20e6c5f7877f00f115a60b08f491f1615a239fcf53072d15a60b08f490de61be430b82350c2a106c124856880f3058437986f90c2e08d47a487c50f96213c3fa88070f0615c40de85cb03b61cfc03c8c888eff058437986f90c2e08d430a841b053e21422b4d02b1f4a1e3c3bf8785197232fc63782dd0ad11e161a6835b055a1e3c0ac902b1f4a1bdc37a8ad10ad2192424c8b4d0d2a318a3bfc77f180a324c6288c6906ce0e6c02e81691fad1dfe4288c1118de315c02e81690efe0702399c7f50e650d7e1b38c970df21bdc37a835f06b616142c08203193219ec36185cb17222b8c2b885a30dd11cf60de87830f0a1fd43d387cb101e1cf43e98cbf15ce32d23e9c49907351cf662e8ae718c5192e56c857082c3164c2ca81608ad30d341ad82ad0dee15942ab878f095a05645958649165d05864cb8b2902c10d865458097130d05862c48591132e27543e986f90de6186c11a835f0ad20d6c1018209001e0d34156873d0aca155c1b0800b0f1e12b401d8b03159e0844113816115a10d862c48591132e27543e986f90de6186c11a834d06b60ab41af856904061cf404685650aae0d543c784ad07d22c0c1748211044e2b6c4f381618dee26240ac835506c2157c0b0864b0c922fac51849d58e7a023457747d3869a0d6c15683610aca155c3c784ad022a2a244ea8b3b01de1f4c62f49978b2215942ab8355069a1844581821315f20ba2325c6f70c9619ec4c4464b8c96193c55b8097132d015e02e80568fa71bdc37987d3170a05623e9c6490c9e2cf22b4c5950ad11d6600d8f9e8ad30d541a68b310c2216243e98c970ad22c0c5948ca105d231a43ac82dd15aa168c56e45698b221f4c64e8589192e2c0c2b447d39662164430882350fa63e943c78b2915a1279e06d878f15a11cee5e4873b19951f4e7d28b310b22162430882350fa633245948adf14911f4e1a6859106b60ab47d289e70ad31cf4046834d166216441ad82ad0b26162430886f706c215a42b2855707ba0f840088b37001612b43c781851ed21f4c0ac8649167a2626547809713112cde2b2873d011a0d3459885930b1215a41ee83e100220d6c308836106aa002406d811505d201341088adb07d12cd633d8652966712743f1882b0fdd2cc62c982132056036c2b285570b2212b45674b2989d60fb2593c07f02c92c0e2bb86f50de63ea2567c57706aa0d3423e8acf09d20ba257cc0db095a2b3a41fc821107d2bc635488539042214a577c3610aae0d340c249e7853e279a3e9c6f90dee1f4a56ec6f715ba2b5239ec5950e792bae1b383969053068c3b7c571205e1dba39ec593105100e639e80390dea056439e8695168d2b9e2e5857090a30d9c7d681c08f430d9c3d081c08e0b1c144284ae588360fb256fc2dd18e52b762d08b5695a3333c64e8c7905ba1c02414c8290df21bcc12484370c3520a62c88c0506b60d34156858910523052530c2350e011e3e5308c5105422dea3acc78f0df21bdc3ac869515aa2da42d28b548eb31be437b86f50eb11e3e37b86f3164e2b743c785a316ed2b3e2bb8ac189d611f2531c3671ea9279e37c86f713ce2d2459985a11669298614f8b7a9493325c5f7870093cf1be437b8acf15a2167c565482998220d9c60f86f90dee15942ab8bfb095a0a9424c8b43168216842cf803c8fa72d0456685a116851e3e37b86f315ba2b923c6c80f0ae11d665c88adf0b4a2dca3abc0191f3d1cfe64c829f19951cf637a8159165a))) (q (q (ReplayFast.packedGroup 6 0x1424287847a9fdb0224041826b01ad105e2bd84171fd718ac2ff4fe9881a0fa2433c72d1fe602a443380fa974307d415381ce807300e45d0439f80720e7a08cc039023115b601c900486c700e42b6429380720d8a148c293069e0a427ebc223041d3f2e01c820f039a074411182c306c53f0637e83729f5f135c5724fad87de058620d83e88073058401c4fab85aa084a7d4c4d707d93d262f085df042a3d227d2cf91157928ae58f89d101be28aa7d1c121148d2bde02c870a95eb2bd457b869315e52ce659c83729f43106c5754a71842a083a4f8c529063a40424d1c9f101de268a537ca4f155a047c5ac49eb93d629c40938a6e95a70b5413c47c58f8a20ec2d58ad30ca53e7e0ef81bc9f370a7413b4f959eba2caa7c8cb65023e297a2afc00d0abd3e2e31c876f03413dfe7ff87ae9ed3008c0e74f6190163d567b582769e9f1efc1b94f4987de333e10883eb05aa135c3544ccb846a083a664c3670e1932d60c48cb50f85331600d800a8eb701743ad4cbf89d60faa65cca9b150e03c44d94cb59ec60dd2552c693154932c6005846f075132ae20483e8994301342da804e993b1b3437443938c920e4a64cc023074d325e1138013036120c615088308dbb19ec36e4c93863a1b82647c6470dbd322631a8578902f205c2f24c8383b606f263cc289034131ce10a884498df076c0cf8c699f6206f2631c71110292df60e98b7c98bf00748324c2b9ec60dca37ccc2b0c49194633d86508de70ea423683ec82c3058437c86f3085e185262ec3ef06e1316602e870a98af00741d34c51845e083a626d03106e531162c1857898830074005406f80b201ba61ec19f18733dfc3b84c2f9ea206fa615c82710d530960f58c14983f103c1f44c1580360732608c3b1167d30268288aea967f2bac59f87c2980b0ec48194c01831e1ec43d787170ea6033419f810e97f7005c1c44bf7804607420c1c32d03052fbe26484c107412fae6038c090ad92f9e31a84ed01b611ea5efc8590f552f4e14b81ce979f053403887271ec92f2614f81be97870a940df4bbf891e2ee623f8478975f16242bc4bab854209ea5d3c7070ebe04ca5d0c30304c20d8a5cbc59307492e4633d85aa971b0a7c0dd4b8b853e09da5c3c67b0c812e1622c900696fb09f40d94b3b837e074c59d81b296f3163c5bc4b7b88a60e925bcc1ed039919d633a86e08977116c25d4b77891e06225b9c34904152c9e1ec8b2696d71efc1ba4b6985060dd45b3cf9b04f12d5e35f86b706021b625aac4f306e92d460e68b4d8c16171a4c5c2c70d110ace4c5837085630acc1a382b089230ec41b843af875e12441cc4b49846a07025a3c48f0731275615281c10caa08d44ea4b4583be06fa40bc81710092d0e23c800707192d0631a847c967f3d8c1b84b3d8dfa0dc259dc27d04ed2cde1d58384847f3dac13d41f18b1e08fc0f881cc96630a8456e4b2f857e1ba2595c1d9033d2c9e0088fee96270a940e04b038eda0d0a57ccfff10d12bbe3f187b095cf2c4c1cc4ae388fe0e32570c2d502812b7e2be857895bb0a0413b4adb83b21df256cc3b107312b5641086e095a70a5c0e981ce95a319ec3214acf81f21d2c3834ac18e162ade3d18276951f0b0c1574a8b850609da544c45b01ad2926356857894631edc3ce49e784fa06b24cbc453132d275636d861c932f09bc803498983c6067a4c3c1d3033d219e247841b0751216e12781cc90a30c2436c484f84fe20f2426c1d300a5211e11a861f0c3101be05e8f650e4e01ba422c281107b09dc41acf79034520c67df883b0ca520ae413862490431ffc436481985422cd2409c61f0c2920462c280170719203e37f880d9e9a0e623a4c74901f1201e1e58803803a013a400c6250ffb209c3d8407b897a01ea3fdc18b1ff9152622585488087063402147f9897221123fbc18b1f95189e25c86268117110c045425d8dda09723fac18b15c11bde37b901a8fe30b0c7c847b58dee3fb21bac36506e91a06377868082b7062c0ad46df8dd61b7a370c6eb0dc11b7637586dc818f063c06340c9831e03221b7c36506dd0dce1b2837286e30d941b8439586ce0e521ccc3670731033e0c780ce8197063c06546298de218a2087c18d021d042e0c6810a82130634084410d831a0432367c6ed0d9d189637886248f2b1ed43ca47d590021fc23d3c8010fa91db6400876c80071e9c00147a58f4e1e923a7c7a70e9d1d1e3d387468e571e9c39547618fea1d823a6c7f50e991d163fa87448e531fd439447238fea1c8a3f1c82b0fc51f6e41587da8f2320ac3c847ed908e1fb23e8c8470fa11f6642d87d88f97208441a475f90421d7a3a1c8210e851f1e41e88188e4f20f439347c5909e204a38fc84f0e3d1ede42688308f6721344084571901a15c22a7c8030a9d1ec63fe854e8f5f1fec2a7470f8ff2153a37ac7f70a9d0d0e3d8834287371ebc1a140038e1e000a066c18f019906261b3839a82f706240bd446b8dea11aa25dc197097501ce00a80728083065402047a9802e415a3d0c18f20d91e5e37890448f1f13248064787859240623c2c0131f811dfe1648fe881b3065c06c40d3832e034a06bc19701ad03560cb80d482bf064c0af415d832605720b1c19302c506160c88184830306440c04113832a044a08ac19502291b6637a86d88d1b1bdc346468b8dee) (ReplayFast.packedGroup 6 0xe9c5f2863308f211fc5678c2b0f852b3e5758005032e064420d809701662f324f0d13d159d26f60ca8193134e07ac4e9835906960aba4b1c0070322064c16a811f02822f5a0f5d025000a159c2ac81970322065414b8bd503d6074c02a81cf174a16642cd8bf1095a2f9424c89630052277a0f5c19517aa26f4812897f17c227840f581a9174a2f4407f803713921c7c07190cc93c306540c88bd5204a25fc5f0836506b2065c1a9835d06962f6c5e8913f12be26d44f080f313be118c4ee80e303421ddc8a0c70b227b023c89e8bcca27f037c06e8b38a27b001483a49bd8322065453480ed137940968128bd0a27300140cb8191227d40960ca897f17c2159c2b09025227927860ca8191136a001c0c9814313c204845eb5025a04a065c0ca805522712b2e0cb81951596274c0148984a27b123424289dca04b2f745e89025053a2f52812c1d3000a065c0c88195227a257c4da9025227f08d404a80b1179940964bf8be106b20d4c1ae834b204a2e940078bdb03761e0c3bd87bf1eee0dcc07181a0a04b00dc81281baa27b074c4bf8be106b20d4c1ae834b01be037459c8bdb001e44e689c8ba4a277009c4bf8be106b2065c0c9835d032a25ac4d3802914162b0c11a9137052e070c1008bdd035206ec5e88a230f0603847a75137832a064c4d3819113ea28bc0768bd49587064c0c889f5032e25ac00280b1158525fe0c98195002200545e88ba512fe44e44d34ac3a26e286a4bfc011002a2e9456181d312fd2b0e0088015174a2f44561913981fe2f5289bc09517992b0e0088015174a005c0028359032e06441ae8195112a257c4de89b5040200dc38f86ff011e41cc5e6497f802a005c561897f17a20d2c1ae835906a62f6c0ca828b04fe27224bfcbd106b2065c1a980dd00520a2c4bf4ac397a20d641a9819515852f8e1ac819306a60d741a5819517c6005c00a8bdb04022f445d28bdd03b2282c561c9bd01ba0a2c5614be386b20d4c1ae834b032a2f8c6468bbb002631fc1008c3303b226f489ac0ff18a543f61dd83b117790b2622a90fc85830b2416081cea2670d943855131802608c40da512f87a200741d249759b7205a4716496392ea03b44b1512d8af62eba895c053009a130c22f8362a2530ec4575512784be11341be5047857e12fc08690470199449604a831902f5448e22384fb0f5d448616182630386082288fc53d030944767df883b0ca92dee26484c1074d18be3178b7b200d446e2cd802320d20ea426183e2a233163c2e15117886e0fa288ac71d0069444e3a387c0a223145c80a510f8026103c11880848073073c19382c1007144362c281b2a217089c10851098a161b5a59fc3b3167d265e2ca8996a207087c88151078422084c112821f220b09041495103844a163c0f6857f041a2de40e58005063e06cc1608292a193089c864510188a6182c107821f0452401a87fc2c705254326864820ea1db144c87650fd84ca02b406a50fb88b240a287cc2270452106287bc52f0d6a1b9a87ac32f064a084a879c4cf09961ea2840c327210143c636c86baa1df005c2c290caa1db408485f86d6a1d70cac37350e98a72439e19286e6a18f431c1f450e58c2a1874133c267200d438e2958363098613043d450e1823214cc3d484c106c5431e00b8585218d437e1f483ed074a0ea4852c52b2149434611485830c05432612382110026089c64b90c921a206d286ec6c30c89436e30986baa1b318ac2fe50d3800a432e108820f036206d486582fb21a5435e2fe90d58c16083a868c2fb21a1434e19090d184c60a4a867c51502c943363dc8372a19706d416481b0903f003c0fd81b08e57178c395881ea193089c0098c97059206d2863cbfb0ada0faa834c02320d1431600f8595049e0742861c50f06c5430601183a8a17f0c0410850bd848a42c285dc2fb042142e617f8210a16f0ecc1b84bf78b362fda85ac0ff006d4276121801f0b2a427402350b389d22d02858c21305fa083a857c245041d42b616f814121570c1c10850a98b2a1872853c6b520594296261839ea1470b1c34650a185c2084284fc22f06aa021c17f813b202942662cd8023213142760e6909b841e0c7c1619088a13307341618213063e422e8458212a12f0ca484ac5370309424e1228595211e419c848c3230309423e29d853d0c3942361158210a117083c844c26905fa0a4a843c595039942162428372a10707b42c785c4a1030c7c109507f843e083a83ec01f20e541de0cb8195003641da83dcc67029a30b283bc00f20ed41e60a68baca0ef07ac0265075832e0644839c243016141b61d58054a0d7144c36a50698b360e92833c2450425418e29b817e8e9f03ec0c4874f0f99415e26090538a660d8a828c5910dca19b24cbc6170c3a265c0e6413f864614c409f8180a0930a74617455f81a200342af90458106410618390148cc70b1c4c5868d0cb6198c7f250398cca262a3dac2d10f6940be7fd821aa05b14d4195866b0dcd40ae20383e8a0430c242fc86d6a037134c1698fdaa03309c406c4c6383be16ac63181be96eb16d45ba50178bd616bc803501189a61a32807c57f035d40361ea85c4a01313a41f550058c623f4a800c24518a13ffe107832104213ff62c4862b0c3114462ae855b0aa20014004801f004612b43198ff91fda1434288847a9ff3)) (q (ReplayFast.packedGroup 6 0x12ac373861d046a091456d8c0292fb164c0cb8193204e0e84002802307560204601821512f5204e27584e912d61eec44a8c7512fa10bc633819703261e1463d85cb176631941a9834b07d20fbc409821505d20842409c5930ab20d2c4bd8b2b07561dcc1d087c70956178c373881292fb25ac3dd905f215e166c01183e500fa32c24b5c175032e064c03985670ab215ac2b08beb00ba13ac63547bb82ea25f42b38197032601cc2b583df112a017c274896b00ba30645d48c2107661eea4b5c4eb09d2159c0cb819300e615ac1ef805f18ea31ec4b587bb8b960244041808107de08541b887bb0f8e1b0c2f2497d981a01742758c6c82eb09240ba497b83b20aca4b9c4eb17ad25ae275896398da0ecc5d94835906a09e24afc3b30121205e5d881d918951fde7a5829d038113b61248212854716440f5c6330af10786319867683931b0c40b4175832e06440c980b1016e00141f2808281270d641ae820b0036080a048c567032e064c2b0819512fe02444b5895f0126037c246898e8127024400381750126308a0d4c753172505d60cb819112e6064c4b58143132604846134093800a0d640d4835306960d740099003001a2eb4048897f186607240ec8fe103c2065c0c88973032a257c0828093173e21ec0c9896b030e118c4c784ff03d6288c179815b0ed20d0c0ba82a283d702444bf81a9000a0d641a9834b06ba004c801800d175a30cc0e481d91fc2074c0f18c3b0b1e07340f5824f17e907ae0038193032206a40cb809112e625ac08e8c27028200345d6835306b2004c1ae834b200600144bf8c33039207840ca895f020a15840ba87f705ce225436b89948393065c0c88973032a257c076898506a60d641ae834b200625ec4d38201038602c44be809b17e9024e0cb819112e606544af899101de308a048c005000e06a4009800d039213b40498bad00520d4c1ac835d0696400c4bf8c330322064c0f5809102862aa46138125134d07ae00280070352004c00681c909da024c5d6802912fe30cc1a9835906ba0d2c8018191032602440a189a7023a309a049cbad00520d640c8819306ba27d450582010126070c51780ed1845024e0c9819113ea065c0588963143502460d4800d03922eb4276802906a60d64009835d0696400c4bf8c33000e00140c881eb14d208044d381970322024404982a3a0e62fd2049c1970322064c02e8093184e2a9c15181408123065c0c880b114ea02445fa41eb98660d4c1ac835d0696400c0cb81910326269c047811d17ea309c05980b1028226d4159821503d526d60cb819307de083404349a786ca065c0c986fb167a3ddc1f789e1033d13b60d481c912fe30cc0ca8193134e06444da84ed023a047c4ec8005138a0d940cb820d010e0fbc59e49c5832a06444da8197016227144b1c09517e922560cb8561081e427a276c35303520d64009835d06960724801800d175a25fc00284ed032a06444da8c3306ca0d641a9835d06960dcc3dc8f630e3e1bec01b808f03b22fd483a8fe089db06440c9800703520724613814309da004c1ac83530ac2065414a86d5139218f44f142a3841a07ae1f28086839306a4006897f000a159c2ac8197032215ac2b08195039226d40f5808f05462f8c8398bea854706540c881c9136a064c4d3897f035207ac08e808f0026001c002835906a60a8c6328bff13ba312c0c88193028606544da83590696118c4ef80f313a641d415542a3839206a400982a306e61f043a3827f01d10a8e0ca8193134e0d641a9896283d700140038013001a07ac0ca8193134e225415180e31f810a8e1ac8353032a0a8a511c6fb1eee065c0c98b3d03460fbc4f0c215010d07ae0ca8895177631fc0f582d50e161e8c37d871d006e074c0ec81e3191a32a42c781cf052e09fc13a49dd93ba258e07182a3851627220f5c195032226d40c989a70282276408f8c6a839306a4006897f039244d45dd41c98352004c006896300522ec40d48005002600340e481eb01ba258c01482a3176e27840cb819114460d640c8835314f90a8e0f580050352004c00681c901ba037c1b987c10ef2068c17a87b91e96258c12d802905760d640c8835313c22b0c1518a7d811e0a2c53e42a39732061c063906f06860a8c0e04ac3832e064411a809101622ea20f5c1a9002600340f54a23a0e62ea24f0c365032e064c00186fb167a1f047bb83ef06e6021c07082150345258e0e4913f03d7064c0e4835906a60a2c13f8a2283932ed407f8c4a835325fc1ac81970322064c1a9835d06962f840e481eb12e627d44de8a6917a2037489f8a7d03522f6a0f5c1c912fe2f841b2800706b2065c0c8819306a60d741a58bd103d60b544b1814112d644ec5eb89bd174a04a40078acf0df507ae5e881c912fe2f840cb8193158625ac0f580df13c23d3c3d14ac397a207244bf8be106b20d4c1ae834b227226f45618bdd204a44dc89d8297174a06ec007877b159f2b3c5ed4ac3839226f45e8897f17c20d640cb835306ba0d2c0ca90cd174a41dc02a8bdb227e2b0c0e19136a19b2f440e4897f17c20d9489d81eb13c245043d14c2b8e1209ea567cf631eee0dcc07081a093c3037413a49bd832e06540e9802900aa2e920e4c97f17c20d940038005032e06440c9819512be269c4da902503d644e44e989c5039226f45ea89e1091e) (ReplayFast.packedGroup 6 0x15a443183530ac21b64064811f018a06440c989b7157a097431c85d915061dfc4f54fb98ad60d742dd900696bf00ac2258a5f821e29760a680ce9093064437886ef1572417c55d47f387c61b2e2da85ad191103260c983530ac2032436c8a5e835300a412d81a9021d172601383e08193064c0648a5d03260d641a98639051e289a1ecc6310d79032636089290ace0d6406486bb0d1a03146668193032e25bc0c889ff0d96296c2eb85d914de28541ec8bcb005600a452585bd14190f660cb856b0ac206543f985c90b7a0f647dc804c8b93065c1a9835d032a015402781fd0b911fce00c8c2102d23182365c193032e25bc0ca905f0b6e283416cc05500522f2a064c56706b21a243608191032627fc49480c50cae198451980ed0d7a3182062c55906961a3c06486e705b2198432f80c505ba06442b083530d1e1b5c54e8b6516be2cb407986c318b50316347855906961b9c323856106a61b5c0c88187032a136426d833907263e8c37680c50242269465c8a9b096a1b1e3d787ed093d03163768191032e061c0c989f312d228b451f80ed056a0c5425a849f18b61fcc3f586cb206e192c37a80c502190ce60c881930d8d0b66064856106a61a3c36b819103260b6419c86c7825a049c34d8a0486731a3c2ac834b0dce191c0cb8193219a0ce436389a5024225a422684411486181c51d46c7872612fc15f856106a61a3c36b8fa30dda136c26c8197030e064c2b5835d1092167480386c70dd23004090896904be290a600c197032225c412f8a9e867315841a9868f0dae3e8c1c9855906961b9c3238c01067143360c88193154204845224fa38322064c7d14c01832e064c4d28121063225a450c844d0c12290a4d2c197032225c42268441153e181c54b43938322064c0ca89a5024226ca19cc3370672136c26c8191030e064c2b5835d097e21243ff859d105a401c3618625153e048452142d98d1e15841a986d7032e06440c3856b06ba06541c9900720e60b6454e898d16ca276c5b18b610dda0be415f84bf04be1134600871b206e15a40b7816b1eff1e840a6810a85b3065c0c8818705b20b6c494811f15762af44bb8f7f157141ce0cb8187032606545208a5f14ba25bc4d48a5b05b20b6c7bfc6ed057e097c2268569180320bc361862487271a3c2ac834b01921b9c323856106a61b5c2ce82dd07252bd652e811f157526de08f8505157924a60c88193032a26dc08f89a890931bbc15f84bf1efe1a021c9c1970322061c0c98195153a26345b28a4113b62d8c3768505057e12fc34088491096209c8938b610c0e2d6c29384410ffd03262b083530d1e1b5c0cb8191030e064c2b5835d032a281c375904120522a744c68b651482276c29485050726097c12d825316c22b5c57a90070b7216ec3058b6316a62d6c25f802b0896025c3d88c010e2e05340644393832629042b083530d1e1b5c5b2850505f2064454e8529063a06544ed8197131a1bac0c3856b06ba41cc1a1856910de3f3432390cd16c2401c1c98b630b6e2d4c22584bd0dd10e4e0c98a410ac20d4c34786d716ca14143488191153a14a40ca89db032e263449486eb030e192425f8b5f0ffe112c22086c316a60e4c5ad839d196543360c38569105e06544ed8197131a159c1ac844d224e1ba42ce84bf0d162d8a839c191153a14a40ca89db032e26343758567030e0aec15f82b915ae2d8c583905f16c21134135859d0b7a0df45a9882d097a1ffa82fc56b06ba16e48035057819a1c5c1cd4b0381da0ad4581817aa08306440c986a10d2a3e92814c19103261a4c7d1cfa3154540960cb819306a60d7411980150105400e5bd83629f83038c1ba426184c208ca4bac9751c3d3ece286904095cf0d9c1d88ae6996314340b145378a6e0602166c07f219d09ae166868c81b309ac06c4ca980ba000a62bc40707d52e5e81390a5172d2fae1d3845107512f8e80f82890ae22f5e2e98644973f131c2668474968318c435f4adb87d6113c1f64acf880232fa561c011070d2a9e38387431ed603ac093827887970f2c62b4a7d8a7a1b9a53ac40907cd29a613f8a2f83460db413c4a2385aa084250dc58321a5282e22786351ff218d45a0905708f5278e2448fee93c318cc27284ab06c6409c5f7800908f1277e0068f5693bb0d944eb49d9a05614b41f549d38b162b7a4e4c35906a60d741a58bdb00b22ffa4e2c197032241f24dac42f1819269e4d3805900ba2f5a4d3cbcd00b62ff24cac6e52051264e0e0899184f6263e11a8faa930b1654122861892ff172c2b842ad86b20d2c15649738ad6158456f85790af610623ddc19703223eca0bac17512fe25cc02c896b0f7525fe0ba805d00b625ac5e6497d8ace065c2b58195009a015400883dc92d7065c0c88249086e02da44ac1970322008421880b28f7713ac5fe4093803a159c0cb856b032a0f74049805482eb13a40c981970f760034040821502ea1e1444a805d17fe308416e883504fe2fd244ac35309d213ac1a582e9042608d40c981970f76003404082150f0a319444a81a304fe309a44ac96b09d6065c0c987bb001a020c1f781950ee21ddc7a587bf06e20eac02780550036074c0de8c6690271b0c24282890c891eee4b587bb02ea22540cb81930f0a15641a5800109d2204c02e8bff18322ea461085cb085e164c1f483ef12fa)))) (q (q (q (ReplayFast.packedGroup 6 0x65c4b880c50b1220848938fa3105a2094837885904ba18dc31c85d70bb22a6453d8a95047227aa0ddc1730322045c064819305b212e40dd85190a3a2a6c52e8a0682e7064408b83530ac21bb40b944b98322045c06483930ace0d6425c84bd15322a4c18a868d055a30040c88a9f05b2065c4b8859d0b7a299c01480cf20de20b41be43158322065c4b8819313e615ac2b0805f00ce417454a42ad8ad60d7415642d98322065c4b8856b06ba11342258a9f15260ab62db9006837703240c88193022e27cc27c819712e20e4c0c3856b06ba1ffc387854f10c21e2c7e4871b206e06ec54f900720be16dc5338a9304b60aec5af41bb819206440c9811713e613e40cb8971072603142b3835906a615ac2b0861f04be1b6434686891f4616742c5825d0bae176454a89eb03762a6411c8a7b057241545af805f20ba2a4a11cc191032e25c41ac83530472017c0678029052a0694533423986a615ac2b0835d046610642bf81a506ee170a0ddc191032e25c40c989f306a60d7406f863d0fea29ec02f8233033206945338029057607920b9c6d91545045e0cb8193019204844b481bb1486113412f8191022e281c37581730a3e0e4c062856706b2061c1a985610dc221ac436882706fa16740e186d71f4613dc3ff84bf0d1a43320e1c3530ac243c20ddc1910326045c50386eb02e6065c064812112d2147c1c980c50ad60d740ca900710421b847d186bb10da21bc27b8ccd0376433482f85b705b228220ddc197032625a40c382bf097e1ffc36684410ad228ec129860b1431045e0b981970326032409089690a3e03142b383590322061c08b8a430c12181c4108a19147602dc0e18fa304a602542208c1918421bb43728c1d0d12433433e867f1939045e0b98193019204841c980c50ace0d6408b81bb219a198451680ed18c21b9434441bb832e064c090896914320254226825f0de222ac095851f0726061c25f81c30ffe1bd43cd882d0ed608e41be91250b4203b4617411782e603240cb8193024225a422686f10a3e0e4c0c386131476025c0e181bb219a198452e8a2d147e03b425a8116837712fc0dd41c383260d4c2b084f70db2291a0ddc197032625a4226825f0de2159c0c3856b0ffe1bd42a7882d0fbe1c6c1be8423019a16742cf838f004e0f8451b4173832e064c064812112d222ac0958393018a064419b831d02de05ac18c8315140e286451686090cc2290c866844d208e00a43858a090f06070c0dd8c9f0dca0ab2064c1910326032454e817316c2149418e8319140e18245794525832603245208191153a05cc5b088211f220be4282819513b614945b184bf057e1cbc0cb898d018a061c4f88a070a521b84436886f0ffe15a4220825316b72d6c3058af293e3065c4c68191153a061c304860715e62d6c129852708821ba23d0c529192505ce0ca80c913b614945b1872f032629040cb898d03222a740c383530ac244dc021c25f097e0afc17c804302e605c40b6834320de3df47bf404385f21414226825f097e0afc374854f02de05ac38d87a1029a010a292c72f019206544ed81931482065c4c68191153a03142b38359030e0d4c2b0852505760ad456b8b2d20be19845b08a07089a1b6434487b51f22191c5a98505097a27c2397c0c903222a740c983530ac21bb489b4525819244ec89c8525032a276c0c98a41032e26340c88a9d018a159c1ac818706a615841ae83430f562e4c8378abb10b21cbc5a9913515ae00a436c868d1f2216742db850504ba07945b08199089a17640678aed00be08ca89ac0c9227644e42929134a277064454e8193063a0c545038661165944e60c980c91482064454e83530ac20be489bc6d91f2144d60ca89db032629040cb898d0ace061c1a18abb0f6a2d4a55dcf7d20de12f45af4525832e263412d825f15ae417c5b040c9818a065c0c88187032624a4064811f05de25dc29285410a9612d425e84bf156a2aa455d884914ba281c82b90d30ad2096c12f8a6d1f722ae2869c56703220aec3da8a6ca0af159c1ac886f173b1b7c323868894bb159c1ac865f0d1121260c88193061a0c4c54687898cc2281a292c1910192047c0cb897705de24a40628359030e064c1a9852514da00a412d82bb1092281c5ce8ab90de211340d4830d151a198455d85a10f12412c06780dd0e722a0c3978a35007d1e2615d825b005206440c9835306ba017c032814d13d6043c119875503321e2401f41a98576096c0148343035241bc52e4b9d832e06444bb81870c0e182455880b714ee1104381830f173a415a424c9290576065c0c8811f12ee096c01482ef030e1bac18981a90ad20d0c0a6886f20de033c2a186e08a4b0644064811f032e25dc49480c5030e064c1a985611092149419a82b5057e2a3455d905f157211343308a071316191c3328ab50a461b7c43687ff0db226da4c5c567131519862b3866113151496064811f0322064c292830f062629dc503861307d920861a985610db11496064811f1092065c0c88977018a061c0c983530ac2434c129825f14ee2ae47dc860b0c122aa45588a0721e2112c29286d70dc226dc41050d38192047c4248197032225dc17789290ace061c5c983430ea641bc5af8aa921a61ed455d50d38192047c0c88929032e25dc0c3884905de2e4c3a9834320de2d7c5548fb91572) (ReplayFast.packedGroup 6 0xddc3f98ad68217065c4c6819513b6054c576854916a6019412b814f03222a740a28567030e012c3b187650ed200a43a98ad702161ed40b585bd0dde0d0a021c0430b7a18dc5ae8639160e06544ed82bf02b6065c4c6815315da019412b814f028a00fc2e6856706b20d4c2b08295091a06641bb821d16a62aec3c94043832e26340a98aed04ae010c5b086ed029e06544ed81450ace0d640c3868d22761bdc2db8ad716a60aec55d834282b7065c4c6815315da095c0218b6100ca06544ed856706b2064c5ac808702b616f434686f70b6e26f456b415b832e2634223815315da019412b856706b20d4c2b086390c6e2c1c5ae8295091a06641b48ff682a7065c4c6856706b20d4c0a9867d02b6096c12f8ad716c21bdc2de8639206a2c1a0adc1530cfa065c4c68191153a00fc0218b610be22d64223806702b61c5c0658095012e2d6a0adc197131a00fc0a9867d00862d842f88b5900ce06544ed835906a61d9c82a81eb160d010e28286ed029e065c4c6819513b6064454e8145007e17342b38359030e064c021844d0b7a1a3489d859d0f2e20b4417882720de15a434b82b515ae12e43da866116a6281c25e85290f61054e0a78197131a06544ed803f0bde17e45b08b5900ce140c0a9876702b609ac06e8b0684d700fc1ac835303d5054e0cb898d089a097c01f85cd1055053e0a28197131a06544ed803f06760cf417a815305e6053c17c8aed160e2d942f78b6104d600a43bf8ad684d7065c4c6844d032a276c01f85cd0ace033c825906f097e20b42de86290b3a09aa36ec25f089a3f12366c193032e25bc5208145007e095c12f8a150bde1a6a351c44d0ffa1e5a34ec70f0fb20fea34dc1910326296c08f8ab88d2f00a415d80cf02a615a2345c56706b21a2c315803e8b7b05142de8b628cfb05140c881931f4917ce18986de8b7b06440c98af4897305140c88193165a2a1c0908a2c87b31edc32243978cf61f121cac5f31491051601f814507da084c10883eb0bf2436a1bec57b0c5644b418a86ad0bf507ae1148294828b06440c9814520ce319c0c88193028a07ac63d855906961b9c01f83ed042608441f5841b046a08a42fc842f18ca31b41be83951f6e1a6434f8b8e872b1a8c34e869683d7164401f821107d617dc0f5437d86ce065c0ca8fbf0efa3d340e981d915d641b45d943158c56162430b42d9886e0fb2156c25f0c4908e612f844d1001072625f8b2e8387103c1f5409198d6159c2b5896307be024208bc245182900fe1f583ef0422085410983ed0322064c0a2803f18ea184c21781c318da045c63d41738b96072208bc5cb06ce0722064c35906a60a3a062c0c50d361a5455f40c5954a2a7201fc56706b2065c0c8818703260d4c2b08195018a032408b812d024e266c4b2803f14021bc412f844d02e608e450381c306261b5c3708a0510d6219427b88270dea0df425f859d0d1a280a11cc0c9022e04b409381730326064401f8a01025e03140dd8193032e06444b2844d0de222840c383530ac21c2c36c8a0509ee0bc42b8870f0b9e216436741bb832606440ca899b096a12fc4fe8a5d140505ce0c980c9022e049c096819106a615840b982f10db228120b9c117019204b4093819103261474503851b13f2184c4f6830f032a266c28c89fd14ba280c15f819712ca00fc500844d04be228409780c5030e3f1c2cf89f5073a0b6465e8f53072900fe0648117024e04b40c88193007e147428d8a070c0e27e201fc0c9022e04b409381bb02e606440c9856b06ba401c4108a0509ee1bb42ce819712ca06544cd80c50ace0d640c387ff0f5e1e2c3e8803f13ea00ac1e283690472280c82f868900aa0f645e542398322064c2b385610c6e12344fd403f8322064c2b5835d200e2084502859d032e25940ca899b06b20d4c1568fb9140627a431c802904b600fc51a89ee837706440ca8193133612f425f89f5055a280a0b9c1170322032409681270326208450282f10dda065c4b28195133603140c385430882112c4fc89f50c0e182c1568a0713da280c1898253057e19d208bc0c9018a065c0c8818703260d4c2b08393022e27cc4b881730376433415f82390a8611342208a9f152e181c30586d9140e29cc7d1831b04a60be433a423981920e4c0dd90cd097e0afc0b981910326045c4f984f9032e25c406281870472281c28e87ff0a9e21b438d9037062a1b8419b8b5f0a4a2a4c0148fb914cd0c5606483930376433425f81870322064c08b89f309f205cc11c8a070a3a1ffc416886d032e25c40628a9f0dba449a11cc17301920e4c0dd90cd097e06440c9811713e613e40c384b90a9e40dc38d82bf032e25c41cb8a97047218244108a731f46094c04c863716be032c54c8315152508e60c88117072e2a5c0b980c9072606ec86684bf032627cc27c81870972153c81b871b0dea1f7c15f819712e2159c2b58c0104722d7c2928a93004e0f841c7841c872f05cc06483930376433425f81910326045c4f984f9030e12e42a790370e361ffc41682bf024a065c4b888c70ace0d642b5835d0c0e184c54f8c0104720df45af85a11526299c292802707c208243858bf70f460e5a292d0370e36297a25cc0c90322045c28d8a970c26084a16cc3530ac218d436c86bc8473167408b8c0103222a7c0648393037643340c989f309f2)) (q (ReplayFast.packedGroup 6 0xd640c3810b02a616f40a8864b10ca2e720a9c4bf057e1eb2085c1290326010c0c889ff032e25bc0658095143a05140b8814f14820c440ca89a9007e0d640c3835d004e00a40158a0d1496042c2de86ef057e192c432817b0dc2281c356860f16ea31141054129829e0d4c2b081288197053c1a98561019604a634786d48197064c0218a41028a06444ff8129032a26a40cb896f116e032c0138029141a1c2c3bb815305da0bac50a819f144e1e1c0d2804717fd054e0ca8193008626a40a7819712de032c0148a0d0056292c08585bd0dde009c01f856706b215ac1ae817b02a61ab45ba83e10412082c2cd8c4482a7064c0218a41032227fc1888195135205141ac81870696281c5a085291606054a0bdc3530ac21b52085c5670f69032e2b38359019606a40c98197008625bc085819113fe06544d483590696411c0768153855e28ca065c193032e010c4b7810b019a1cd4432906f148206444ff8311032a26a40a28647019616f482380ed01de05b45198a550dbe19ac50340cb829e064c0218a41032227fc188803f030e05440bd834305da0bac50a8a270bea032c32b815282f7064c0218a41028a00fc0c886f10dd62e8c34d8a070d5a179c0a9c65d0af105460ca8193008626a415a82b91466289c33080ca829f042c0c98043148205140c889ff02520c440cb896f0cfa053c29f850109fa29bc529815102a6281c35d817b03d6033439a81c910ca323a0f5c195032626a40cb896f116e00ac5258b3d06ee32b20e4c1930086290433e82f10dda06444ff8311032a26a42b38359030e41bc1a182bf03531a242de417b8086064c0c889ff032e25bc04b8a51012a28740a28153140e053c0a8810b148200fc2e6860b0f421be434d41538326064402189ff032e25bc0a98a5102f602543098a1c82f7010c0c9815314a219f40a784fd14a606440a2850114de14fc52082f10dda042c4ff8311032a26a40cb896f030e2c0c51986610b7a0afc1cd83430e2e1db4066817b004e00ac0778a4b14aa0e743c741538326010c33e814f09fa294c0c881450a0229bc29f8a4105e21bb408589ff062206544d4819712de061c04b8b03146619842de82bf07361c5c3f180cd004e00ac525878f071e107a0a8c6c50cf9053e0c98043148219f417886ed021606444ff8311032a26a40cb896f028a061c0a78695140e031c52880970a4e2c0c0e48a330cc216f2063c68f0ab20d2c0c88193028a19f40218a410d2a281c373803f0ace0d6406390730d1a195c896414f8326010c52082f10dda06444ff8311032a26a40a2803f0b9a159c1ac81870d9e215c43188650ad20ad415f8a330b7a198450385291739042e0c98043148206444ff8311032a26a40cb896f028a00fc2e68567030e15342a38447089a1104537869b14a217c42f6867d142e031c36788630ad20aec15a82bf141a28cc2de85b92145031e0a2819103261a54025c607140d010e0a2803f0b9a065c0c880431252047c4bb88d10216053c025833505b60c3c42485bd097e054433e89b704ba217442f88630ea61c5c0a9810f0a4a04340a6844100ae031a0a9c1450086047c0c8819712ee24a4085814f00960cd401f85cd05b605444db867d04ba218455d8aa910be209c1878a77061a2a34013802914da44842ce85bb0f2e1a6a0a8c145008624a408f810b029e012c0c881930626281c1878a77061a2a340cb897705de00fc2e686090d3611340a889eb0bf22ab4033850302a6056e41687dd07f5054e0cb819112ee11341564151889a019410d87931ff641bc41280cf0c52009c014859d224229b20a7c19703220514021811f12ee00fc0c986f10dda1a6c55e85ed0bde2ab404380671735042e0cb8191028a010c08f897704a6097c53b869b0c12065c0c881450086047c4bb825f0d3600fc0c9825713d617c455680670bde19f435d80c506aa2fca025c191028a010c08f82ef1252061c0c983530ac2012c2a084b5097e12f455a85bd155229748698a070ad2415c34786d52081012e0c881450086047c494803f0b9a064c02582b5057e0ae454685bd1506198450380cb0cfa26dc820825d10c2215c432810b0a462ad4332898a8217065c0c881450086047c4bb81870ffe113436f869b0c8e1a2a065c56706a615841628b410da9012e0cb8191028a010c08f897705de24a401f85cd0ace061c0c9856b073615a43d583430f221f6c41388631f923df455d8aa9021606a4065804b0dd226dc281815109fe29bc0878ab30bda009c1bb869b07c6167436e404b828a010c08f8191032e25dc177803f0b9a14fc312869b009619f436780c50c0e18243818ab08097065c0c881450086047c4bb82ef125200fc2e681930bde17b44f58aad00ca0874025913f07f9032e0c3804305de1eac085839b104e1c5c0cb8191028a047c4bb803f0b9a064c065806500ce27ac53785f1055a1a6a085c19703220514021811f12ee0bbc01f85cd0326111c2268a6f0d3617c44f58065205d010e0ca89db007e159c02182b5057e12e433185bc808706544ed804301ba03245834043832e26340a98aed04ae053c0ca89db028a061c021854b0a8a12fc02585bd0ed244ec1a1404386a615840218b650daa065c4c6815315da019412b819513b605142b38191032615ac2a48b530216151c28184ff209629bc5ae80270052) (ReplayFast.packedGroup 6 0x159c2b5802700563f8c51b40c7832e064c0218145018a04844b4804b1486147c05f8393097e1bbc063803e81971c2c061c7a304f1012e0cb819300860514062812112d2147c05f8393057e12fc377803f0b9a06440c3810b00962824061854f0f621ffc38d87db10c2043c5088257021228e42f680cb1f46285c34986e9140e0c643048a18821f064c1ac83530bde3e8c31c9035144104260cb819312d2159c2b5825700d2033c1fe802700560da451b85bb07c5032e08585cd032617c42f68a170d9e3e8a061c043028a03140908193032e25a405f8393057e1bbc01f8191088e110451c8a3b0be228443038257140e0c740658108809700fc0a280430242042c0cb819312d2147c05f8393057e12fc3778191030e030c2238441147228ec2f68fa3021e1a4c025410f8242064c0cb8969030e0e4c28f810b0186111c51c85ed1f4617c450b802904b6173408486cf02d621743a9810c8217064c27b84f51f4617b451c40c38052096c061854f0e360332084c197032625a42e681870a8e111c51c85f10bda285c7d1856910c61b3a062c0bf028a010c1c982bf007e159c0cb8191032615844b889f3018a299c014810b140e04240658447089a2a5454f85f10bda27ac35d82f500ca2fcc3fc8415091a2a62085c191018a299c05f8043028a00fc4d283930322065c4b8802904b6064c4f984f9057e12fc37785cd030e1494417854f0a362a5c0858607153d042e2d08796818b06440cb8971028a00fc0c980c51802095c12989eb14e617c454a84470c120422062c0430322064c4f984f9032e25c405f814507260afc377803f0b9a061c0628a0701960424223844d08822a5454f8a970be217b430589eb1f4629cc17a86cf06362f7a084c145008606440c98a07019614744f984f9017e0e4c25f86ef007e17340c383530ac21ffc430825d1f461b5431a86be81970d4c2b0868f0daa40a2062c0430322064c4f984f9032e25c405f814507260afc25f86ef007e17340c380c50196167431586a3153d032e0c8819313e6065c4b88567030e15ac0638a9f0c0e26943048a970dea153c53987df0e3640dc292809908462d7c013838f07c22a4a063c5cd030e08e2062c191028a010c1c980bf007e17342a1851b152e03143038a9f0322064c4f9819712e20afc25f85670ad610bc156882d105e2aec29285c9152503160c885430b9a167406286290c562a7a062c1910a362a5c26d819313e613e40cb897107260afc2e683530ac220b44128abb10b22a4c12e85ad1f461b541ca861306f902fe0218145007e17342b38359032e06440c38193032a02fc09084f9024e25c44d98aa1018a1ed434686f7152616740638a9f180212f43788797105a2aec3ff82b50a3a1e2425c40c58086051405f81210322049c5338145008602fc0938195032204844d9819712e200a412d8aa1007e17342b3835903261a24346858b018e032c067805f00ca019c4f58a950bf225cc7d186570cb6196431880c519723182065c191032e25c41ac85670d1a031c2ce8195136600a412d85610e7241bc3a987d1105a189c3148a99153e16dc54984bd0e6d031e226844b153e16dc54940bf8086051401f85cd0ace0d640cb819301961a3405f80c7072625a4084810b089a112c52185b7146d042e0cb819312d22824014825b02160332084c197032625a4504802904b60aec0c889f306b2159c346859d0b9a061c1a9816902de18ac52186f10f2e1b74416882f1efa40ec08481e503320a1414a8a208217065c0c98969141200a412d819113e6147c1ac85670d1a16740c38561032a1ce4837871b0fa220b43148a430b6e015451b8b99097a0f142a7836909e6123451e40c786b2159c021868d0b3a031c3238145007e06440c9812d021627a4087862b1401043e0c8819503260514021812d1336065c4b2802904b60aec450812f007e17340c386f1089a1e5c411882d105e2194837903b019e07943838f650e861c9c08781bb140e1a842f9410f9efa0aec3ff810f09ea13cc7c4819b00e102fe0a2804301960d642b3868d0b3a00fc2e680bf0f6a04a40cb8191030e064c1c98969115627cc5218a370256147c378844d0f2e12f4015882d0f4e1ffc1e284f509e63e72094c3590ace010c346859d028a00fc2e681970322061c0c98195025e04b44b288a1133628044fa86f1089a1e5c25e802b105a209c3d383c500061f0408587b109ea2d52085c043028a06440c9851d0a32281c52e89fc819706440c990cd025a280a063c56706b21a2205fc56706b2064c05f86f7148902fe02181450ace0d640c88193025a1bdc5014043828a159c1ac81970326010c520896f0196096c12f8a0d0d3602fc37b85bc817f00fc02180cb028a064c520819712de097c34d80bf04b628341298a1d067e06444ff819513520d2c25f80c7021a03b43f88a32818f010c06586cd0cfa064c0cb896f04ae285401f81451482097c34d85f1149e1404223833d068206444ff85cd030e1d443a988590f5e1b3c29380c714a1030e0b48171207a043205fc193032e25bc12d8a0d04a6287412b8a15032a26a41ac835d004e00ac06180bf149616ec10582090462093c5e640cb8326010c520814505ae06440c981450086053c06589ff032e25bc04a8a1d012e29443098a070dd604a40b8816914820c440ca89a90ace))) (q (q (ReplayFast.packedGroup 6 0x68a17cc5d50ba2068c17c8644867b0d94405878d13ba1f2c3bc86450bba068a17cc7cb0ee9075e0eb857507360cf41b4813b0b0e04ec17c8395050210541be42f9883e0be461085cb1831107e70985cb1c1d10562428bf505f236fa1bec37d085e0fa40f583ef06ea0bac3de81d90f9633cc86e8cf686fb384c70786c306f90e5660182f91bf10cfe0ed83b116710a6e2bd8c1f1bde106c89441d78aea0e540eb839b05360cfa1fec7111eda0f8e4c781c0853704ec242829b05ef371c2e58dc285370a041b282758f1a1de40d1821504220b547ba421b9eee3dac51741d78aea0e6c19f83690276161c140827507d20fbc1ba89dd05d61ee43e087bd03aa075c7a587790f96068c32282150dda174c17b820f182e086c11a8ffb03820a6c3d5427585020d942ba8573083610a421983e307fa184c109820f05aa08540d187710eea3d347b587cb031209d4321848f052e19e433943fd8aea15cc1fe83eb07de0dd43dc87bd1e9a1f2c0c48643091e19e433643fd8aea15cc20a85cb18320ff220ac5750ae630841fec4dd06c61294341866c87c7106c2ba857310161e342b887cb0ef23ed432181a103122bac33c81d3091e0eac33686070b8d0cfe1b28575073604ec6fa8df10d86172c40587cb067e0f862428db8867f0cfc32243958aea37a41cd8395078b12146dd439b8dca0ce21cac281027638046fe83938d86172c1bec645106e20cc41c87bf0f8e3f0c3bc83751e92176c0d1413b844204ea19bc1c30aea0cdc1f5413b881e0d5462881c3045e0cec05f832102760ba21bbc22b21410d0e20d82350c390d062068362867f0a0c6dc433d9bda2ffc17c433b86a20bf417f80bf87d60fa405f8086867313a480481c3066f10345ab4335898e0e82199c42f183d0be62b9842f09560e841f48fe907da115c17c4319890a0a241b2880b0f1a27743a1877907de03ac80f831382964182188c3ef061f0eac1774221844208f4107430d86ea3eb40c442f98b222782179c36522390bbe1b28b3c80f7063403d418f831e448a176c5770de50bae1b28b4a8243162409042db86ce000a16bc40713b10b3684c8bf6858b15f4806423b847641fa15dc3670fa5010e25f8042840f007c42d4205840e0d5c10242b987aa278a15ac22914350ab684e90c4850b162c5d0426b8afe420a12ec6311f9d096e318905084af117480b4253848a42a2062c583018908e618382cc843b166c86041eb8b1a44ba0f3c583226107961988a7c83930cc488f41bb8b3632620d4c2d32021069626290388337118480c4187864a43da0bdc513204105be2c28bfa82a7145c235415187de0fa20a7c3bb06e505160e781d103d2079c882412f88aa0352094c37507de0faa090c62b0b81043e14081a0821712641cc41098a161b52063c3010d5e1b52062c013046206c205fc45501ae035400683e50111012e22883e880870afc340403f8322064c01f85cd028a010c0258127025a042450380c5017e14fc2a1851b13f2031c50282f10d9e217c4138193032e06444b28607055a2802063c191032605140848a070086012c0968127007e031405f851b13f218340bd86ad0af217d410840c586a6158434786d5067102fe0c88193028a042450380bf0086012c0938195025a266c25f819712ca1bbc01f85cd030e042c199830f13da043c0628a050d9e21843ff844d0c122802062c03f017e1bbc0a280430096049c0968191032a064c4cd84bf02160ccc0848a07061e27b408780c70f2a0cdc0cb89650b9a061c06289f7025204844f5412980d2086a087c19103260d4c2b084f709ea28144fb860f072a1b52085c1910326051405f80430096049c0ca812d133612fc0cb89650dde00fc2e6810b105e043c4f582ed04ae031c2a384f709ea28144fb85ed0c4a2802063c8630b9a06440c381930a9e1b3c0638a04821f064c0cb819112ca061c087854f088e11344fb85f11401043e0c881930251042e05f81450086012c0938191032a064c096899b057e065c4b286ef007e061c08789eb021604a627b84f5140a17e44fb410b828a064c0c88043009604b40c380bf0dde049c0cb8965032a266c15f810f13d612fc01f85cd02162814090c5ef04722802087c2ed04ae15a2085c0bf028a010c0258127032206540c9812d13360afc25f819712ca1bbc01f85cd030e0bc4367856910c2097c12b87ff140227ac22385f113ed042605f81450086012c0938191032a064c096899b057e12fc0cb89650dde00fc2e681870d4214741898109140a13dc17886cf10c2218c3ff8569088e113412b89f7140217c44f5410980960c4c021851d0d4202fc0a28127032206540c9812d13360afc0cb89650dde00fc0c3810909ea27dc2f685f9140227ac12f82ed0ce9042601f81450086012c093812d018e0c4c28e86a1017e06440ca8193133612fc377818715a9031e0c9819703222594223844d13ee17b450040c58bf20842025c1970326010c0a280c5024225a41c983530ac2031c27b84f509e63e8c51e86d5009600a40848a08809700fc0a28043018e0314090819309ea28e42798a3d032e25a40258a43089a097c05f8393057e12fc2e6810b02d2043441587548213064c51c819712d200ac08486cb146d042e0cb819312d2113412f85670ac20334837882d0f2e167c2468377146d04260cb819312d2) (ReplayFast.packedGroup 6 0xc6423484c909960fb41f583ef05d6074c5a84319850215d423a84e90a2e0dbc18c8b1e861b136c186436f9b860dbc42744db85020d9418c8f61150a27442e580ef1bb10c361408b250632383c1868ab686330a0429f42f985020da417c857508ea13742728318863737c426d82848083010426084c7094a0a1414089cb0986158c1b4858706ca15d42888afd063611ec27484eb0a2e418c58f8a7f0a5303b46ea86c3075d0c6e06d831b0a3f418c53f45118082130426384a5050a0a0426185630ab60da42c38365212e29fc18d857508f60a0484b8a7f09d213ac816851716422c7c84082af069e0ba480a8b05144a1a5408f8de68637272c58480070012036c237831b03e22c6c06b898100563394673812b154d0106020831d895a14ac29983ec850b36e46f88df305060a141508dca850b0d9413b8f610f46172c3df8df5025313a409441778226272a020c369008212a42c3859d0aea153c1408177050a006c288848d08f60c6627484bd0a2e0d8c58f8c190d863082142c5730e3105de1408369212e05dc14282f983ba1232142c66b14fe272c5908529063901061b4858700120a1402080db20c6119423780070b3a15cc2a78281163629fc4e5851f063a073c57e81d301da0bac6da8dd505f20c6218ec647034a19ac58e8b2100860c7457c8fcc8a9f136c6f8454d84ca035a2a5c39d1699152625183cd0375151e01185750ae612ac0dd821d0b6616d43368613039915160e982970395150e25283628a7f09dc41e87a30bba2daa292c1a10a3b3d543ba451b8c5a115c2e345178a161b42282c14b011113de2b98213041e07340e881f52102422226dcdb9050615d41cd8df50d86191441b88390f7e1e94094827909d60b746ed44979832124e12282cc87e7182c30043c59eee3d8c3db81a106e6169432143ad946219121b7c215215d0d0e372866e866f1e8c19b81a086771de43d28a2e866f074c5e9827686671e94534431b83ee014a17bc42f07da2e5c1f442f38dca0cda143d09f07d508de822808483bb141c28783ea83ab0b5453040bf83ba0da42ba8573097a02fc23f815b085e0ccc7f483ed07d2161c0eb8237074214ac0ea42378ae608da0ebc48517e907565cb83630012128c23c415b890a36fa05fc1dd02b6075c1b482f703aa123c14382f31ba2123c1b28575054a125c249831b017e0fb423e843301b60ac46f0817f1b7e0a045808aa7025629e218dcc0b181e0d942b8878d13ba1efc3888373037e110c0ec81db07863834389857b0f620fcc70742f386d215cc217833307da0fa41d0858707de0f342d783d106ea186430a87b9046a14bc7a581bd073e2c4c40b4287897a15cc60e8e11085e0ccc7f483ed0742161c11bc3cd0b5e0d8c297861483ab0bdc14381d5046e10bc19983ed07d20fbc1ba87b91e9620ec1798dd50b960eba179c57313a908de6e88c0d054a08dc17980bf07d60fb40e18a0b083d0bce23282b105022bfa05fc4dd09d613a420f840f04420d54117833b202a02fa11bc2b105022bf20eac4bd06ca202c2b8878d13ba20fc3df83ef06e60fac1f4844309ba13942178c0d06c612bc6e88711054a2c4c17981bf166a0c6c0ec81d5046d0a1e25e8573183a384421783331fd20fb470b84e509d20d8c1438e1a846f08dc1e187d10f310cfe26b83ea85ef12f41b48573180637e421783331fd20fb42c382f7091e0e841e684e506c50bde6fe8c0309ca13a41b18e01050f1b442518bef0d862e220eec15b03ae07741e28287090a0d0c242828705ee15ec60f841b03121f0c3d983ad1b810bde1438485067e0bdc3e187c90f9a3ddc41f871106de36d225ec42908060fa21b7c2a50ca62c4c31d823514e2068a17bc18908360fb427482f6867f0cfc1a1c4991b690cfe1a18db4850f12146e241dd83ba0a1c2bd836f067d0eb60ed83b117210cfe70a84db067d0cf66048372850f077425e833d075a0a1c24c8dd4892b083c11a81bc850f0c343c188371082375460b8c1b0aea0a9458986530caa06fc18d867f0db6075419c8e190d2208dc3228557050e192a1d6c495093213dc3df83ac89ef0d943bb883717c636d224ac5cb06ca0c343bb883717c60eb43dc8f4d0312106c1f684e91b8d0ebe2748dd8875b0dd414082f8867b0d94405857113ba1f2c7da87bf061a0ebc1b98495075a0a0419e86451836305c280869c897b0d9470b84f70b96386c80483ef06ea1f043de87bf097a371227bc33d09b70a246e24445842a332a0eecdff088a37f42bd8dfb07620dcc3de87cb03ba2b42222c365088a172c700900907de0dd43e087bd0f7e36ec25ec7790f962f8a222c33d03bb0a246dd415b83ae37a46f9815b07c207741b7c35518a20a6e16a82351f0907766f88ded06ca10bc1f483ed07de0dd43df84e90ae2172c6fa415b897a0f846f9857b1bde19ec6f4857b1bde0ec42e6829b0f863d8c3d987b706de16ac2d3863f03ba1114312850102b512f66f98df107c2136c25e44f589d2402450583ec86870a941b285730ae21e341798fb50e221b6c0c483431625136e24c8dca897b0d9418685710b9637d4274900907da0fbc20d8cb4861b3ed43df830c897312146e044b58a0e0d8a235c25d06ee43fc12d4423803a0f441d3441585023e6a087c1db021d0e5614e899286fb0cf417c83750f821ef43bc87cb17ae)) (q (ReplayFast.packedGroup 6 0x3fcc722876b893203ea37cce1f0df238723b4c7690ecb0e3c09587650c0d1da617980db050a1da43b58eb10d063bb23b5c48501b61cf419987bf0d7e20e41ba8ec510260fbc8048ec885e7036c2ba8573001213dc12282f306960d640e8839b055d1da671d86f91c5d1d9e13f805d1eb51d961c780090256196c21b824900ee02d23b1c72d01451d4e1418b6709211d461b383fd87fa1e32341c05d06ce121414186830e1a3e7441c85d18ba21912142c007081e307c117835518a2182c142473d85021b7239cc28106851cde13f8735890a0df237cc2810df11cbe14085568e470ccc41c88128e1f13bc1f647038faa212a37bc05d0ded1be635f86dc8def3d6c22280568de70ec417745bd87de16f2377c05d0d060bbc3e686e987de058457546e184fe1b7435f8c6b09ee39d42ab8ebe8dbf123c23a46dd8eee1e8c51746cd87621f343e085e795d63eb4248450d853a138613f834288d7172c5e2440da01213a41f785e6872b38d461d86bf09ee389c1bbc7830f460e5472642f389ee091485e834b169d07ee003840d07d6143404441a98b06089c107857f097a099c12480070b5e13dc110823522160b547ff858506ce002472486970e02172c14b829f1cba396c1bb815b132a0bcc235854b052606a421984e101ae07ec89546cb830e1b9417446c5801219aa35fc36718b11ad62b9843709da09241f686b50c391abe2e5870c8d5b1c2c351c1db0eee1e0c0cf844519051a7663f84f71dcd1a6e3d1877714d11a5e003878d0efa1e940e989e704f11a4687a82e88cff076c33f44f78ae6002427b82450d1f074416181cc8cc3002421b866107d91a2e068804c8d070d9c654467f853a06fa33ec0fd01f119d615381d08cdf03f405d804e8cd741d4332c57304860d34103909b008d198e60490b68cc313b4124813f017119760e681d10586082a32dd117025518fe02f804085670eec0f182b286df013c02683ab03a60aca199c779066504ae1b7805f0256010470184090271170631f87b886df017c020812b0aea04e42048deb06de0ce41cd8dcf0db63824598849905423fc21b7c05f008204ac09c84091bd60a042078e07081a0fbc0038e0b0b961b0c2b4821501b608447ff84db05d20d442db4139800e0fac1f4836f08aa035c7f683510272170231fcf4d1f41179e1f685bd883630422afc5e71ba9151e40588051eee3dac534451785ba172c7b7436f800e0dbc21ac08501060c1c2de436f800e0fac09c80828257036c02f836f0256303402082371c050dbe2ba80d10abe189c31f819506de0fb421a8b9f06810dbe1f28628825704ac2c08409027608de655840907d614b400382368277001c81285ae8257017c09580411b7904ae32d82810522017c020812b0c4e161c804813a8257373c6ef8c0706ce15d42bd812b08fe0dbc1f684750836151c7048b3100f20aea1b7ce0706ce13a4705812d85ba172c7ba412b9bbe373c00480070aea1974206851702561194246836f099213340bf805303e2074c292412b825a2c6c7ec8aa7025629fa28bce0709d2145a32ece0707d6402428bc4691c16145c3618b1e8cb7017c0038bff008237ac20483eb09ca08de26e8469046e0d8c32cc3d7158518fe00480071941157e068800707d618fc2af465587664212325c3b315d5191e144848501d218b688983748c53002431645ad83c618a42d68c788c7f1434041462d81a217cc29880b28be700242f94629876a078c85a46278812103c2c3462587de2daa303c249041d17ce0688f6701660cb40c045ef886e32aa0a8c41b02a20bba2f3c5cb1bb117266fe85cb1c0116f680a807f0b79170680a80750b7b14341f5454b8102021428a9014834b008c0f581f7182a073c0d2854a8b7310b41a045b781022a2404445b58012001c1e880528b5f064c0cb80808b5b1c8c3bb4303860642ea2d3c6c30d5115a60d185e50f8e1dca2abc29d0685153e1b28c4c868709dc41e879f042a3d2c5a4820e82b715d42b9834280830a4402040bf8e7a0222020c0bf008240040ad452987660bba27bc0090ae642f4122822103a2084c18f829282b7075c249815a8683100c1a0415b87c20da42c382810a9e11fc2ba847b09d2145c26e84790a56075c2ab815b09ee006c2568529098613141d98b0d0c6e2c3a2abc4a5097a0d8a2a7c1d70a7d08de20183e908aa08da2a3c46f094a0fac20683928a7f002427bc24509ed14a62428ce4808302fc80080408a2315d42b985108a3f19ec41844db85fe4052096cb0508ea2c6c096851e892f1ac426d42858c020224180911080830da402080bf0b0e151c142828106fa125a288c4a316f611e226dc3010da90ebe131820a87270fb456d9052849b15cc12681d1065618720f9c293054e07ca1b7c5510aa6123218dc55d0ac6123218cc6e50d6d0c3600d81ce83e707cc0e742f98f820dca175caff14f203bc4e341f58a6205fa020c0bf200201020f8c2eb150203b44e6404186d2161c020831b05f2159c2b182810aea15cc186829703e211e423e84cd0aa6156c85984eb0da205fc0fa82eb075e0e4c6ea42eb81e603c44d841f5950227342948b2483e3001c00481f1039e07440e981f703ea093417580d705260fbc041830701090c3617c85530ab615d418c8479099a15d423e90b309d60dbc368817f06190c6600482810ae6) (ReplayFast.packedGroup 6 0x1c2c3d181a906ee1c343c9828304f20b5413b85850df61d0439280db00c604e42e586bd0f1e053407281330ed63a823c9c5851c461da43cd8e488f1f16143f88e7505061da480982768d7b16146b08d4f05061da480582768a7f3acc2c08eb886ef0ddc1b3870b0f4606a406d8063027214fc2c08d7f1d663a0c0a682f305063e6c3c9453f86ee0d9c38587a301b6018c09c853f1b0a3a2475c814d05e637c414186c504ee0a74776453f86ee0d9c38587a30df61d0439280db00c604e4141870d04ee09e42e582d50a7e1af40a680e502663a343b5c211201208543fb413386ce1c1c3af80f101da298c7d781328d7b357414e90671af914fe833834286ef0d9c38581a900c604e470f8e3d0b0204ec3fc41a986ce1bec3a086bd0a7e15fc2c180db0ed60ddc24282831f3a3e240d4478b83a641221bbc3670e1615fc713876906ed1dae1b3870b0f46018c09c8d650ed6354a3b6c28304f114fe1b386fb0e821af406d80630eda14fc2bd8eb70f16390229fc6bd0eda0d9c37d874101b6018c29f8eb91c861e2e242878e8a7f1af43b6836700061f04385806307ea0dd43c584851c3e30a429f87f98f3638ea3c5c36700061f043e686bd00c61b7c3578f068edb0d9c38587a300c604e46ae8d4b0ed70a0c13b829d0ed90bce0b48707008a1d7c16a81330426135c179476182d21daa36ec4851f391af616d86cc824712141e240638502036c35e812306ce018c19d86dd0f1a1c2c02d80591cea37242c08e7b0b961ad473f406385020cec36e87c10e8a1c2c031805b1c391af609181390d7a036c6ad8d470e7a1afc3b0873583b631e4370c7710eea3d2c7b58c83131e3dca35ec281024604e46b28d470af615f46b387351ac109d62f386a28247048c0cc813906ce036c13a86e1050210543c585810e7a1c2c02d80590e72086441488350b960b5406d857504260844130830902763b2427486bc8f170d9c3c587ad8e161cf23c5c05b00b21fe2370c27506ce04e409180db082a0a043d6858103321ffc37088010f163642400c1990a2e04ec69c86b51b291ffe09d8d6e8f5b35c46a7827f0dc234ec3628d8b0cff19fc0ed877b1eee31e213ac0db024604e41b387ad05021cf4385805b00b21fe42be85810c4e09d23fcc72f0f5d1eb606d812302720d9c14087ad0afa16046ba87f91b511eb61408d991ae215ec6cd86e10a2e1eb239ccde50d8a3b1236fc575201213a41f783ed06ea106c23f86df0311048e09180db05020d9c39e87450f7e1c2c02d805900c636dc362872f1c5d018e24280eb00c60dd2091c1230bce1cf2091c13906ce0a0406d81230af635d43708d3f0d8a1cbc6c7412382720d9c39e87bf0e1604a40cc82910f7e1d141408739090a03ac1ba811d02460fbc41a83eb042a11a4108813f14fd04a61408d77067620e46a48813090a04a46bd47fd87de40223fcc6e11a7e145c35a8dac8fef0fbc03847f58b0a3b3a3f9ce430b0a39623f8ce2d0b0a38c23f1c0591bb51f766b885851ad91f6602d80028fab086480f47d38e821e723e4c3f513ad05760ae82ff21551da62b980090ed11f1616382aa8e0b172c38285a6827715cc004813a8f6b172c35a8ed28f5f3afc3628dde8f5b367c35a8d3a8f4f016c02c87968f43172c35a8ebc86b713b4124843706b51e6e14e87998f061e8c4c947979d621b146ed47959c761b146dc47939dce1b146f547918d6a36220a8c1510e7d1e3e1418f888f171b146a047899a6e1b146be478784da401a3bfceab0b063a1a3b9c05900051db63b6857f17b214fc6be476d8ae600246c18d8f0ed3091410781a703991d967bc82788ec334d43628d5e8ea70fd424847398d7e04e41b3870b00b6355469982810a2e1ad46ac46f980b61c2a37bc5170d6a367a313cd751dba01642e58de30d6a3b7a11bcf4f0e7906a61fa8edc8277091485e820f039a09a41194139835216142be8581081204ec313808d01b608dc09c4415882a3e0c33f465b826e1d843d14627871e189c32d46ef89d20fb2314c62907d9179e1d88fb50f7e179a1cac49905421d3a1a1ce2d1d6239c41418f9a85e70fb40fdc2350836015a0d4c343072a1a5c113820f03f6036c88584db05e61e1405d823505aa0a140d486f71b9e37dc14186ee8def036c1b3828304f21e7c39686f700ba028c053816908363a741f6851709d23a8237bce751d7e1bbe14e8f8683530d0c1ca80db050a06a472c46e18dee01740b4841b1eca3d6c1f6875d042a135c10882d5026d0e561ca87648d3b30e463c43958686036c17983950df21b841418e831d660a7435f8ab6872b1a743708e4886870e541a14697844e083c0fd80db2216136c3c282651ffe15fc00386c501a202b41f684e905d20d3c1818683841206b21cac395044e001c0fd80db2216136c04483ef041e08d416a857f050a0d9c2ba82f304921a0c34b8701053a0a7c6eb839b0abd1a0e6fd87531b750e56113800703f6036c88584db01120fbc107823505aa15fc1ca848516d10e5617980db072a0ec424886ef0f7238743fb8e2e86fb0a743a843438ed21d9406d82850df21214141834306fa0a7474486831ce10df63a882770f461e743df86bf0f6e0dd42e88eb886871cf41a1837d0d7e0a7473d46f98eca023406d828506ce15d437c829d0e72390c716897508d6017472386ff0736))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1614e8c2a83e70eec17741ef8ae600241b28f9d02770dcc1f783ab07d611bc1d3410181b6018c08081ef0276160c7278f171d8a12143ee87e91bf904ee0f7810102761ab406d80631bf2392c76084850d2e0a0c0998d8c827704ec2e687b503dd04ee08080db00c6392c09d8ec083df040406d812906ca018c2ba857300123ba47588e3b18fa1f7486f8de9083610b421387e900ba05a402b877f1eca1bfc17982350eba3fcc06f821301ee0b54247837c820307bc080857f06d21e4a080c1ef0202036c094857300121b140f987971be22ffc6dc82850582437c1f08d3702ba10b42138283029a1dfc51241f383e6121414880db02520d942b980090fd23ae463282850506437c1668d6d02ba10b421382c900b21dfc4c08f9d03f7019c51241f381b604a41b28573001230a40fd8e2c83df040406d806303de160c76b8e61090a1fa441041ef81b604a40318c811d6a38fc3328ded027712143f441018ed20402081c235052e2fda080c13b03de17341b485870b3a018c4128283090a0d947ce870700060fc43a18f6b0f961f0407482770c860dcc080810301fe0a843408715078507be09d80db02520d942b98009185238b40fd879482771da42e6812900c6320409d413d85063d82095c981011e29fa092c13d0a6d010602d81990522046c39e8745050215cc00487dd00821ebc4d38237090a437c1d580eb085a109c1d381250efe11bc58d4129873604a414081ef0aae0d9427b811b0e7a1d141408199104220042428f8900c60a1409586c51b1907be39e8745067620e4094828100c615cc004800701b631b476b8e330af608dc2428ed507560eec1e28ad101d21054689879d1db203f4760827900a60b540f78211042608b40f947fd81fe03a227bc05d0f5904a6094839b86ca20943d6412982520a042ab833b10721f0427b86c5073513de0318801090a204c1ba87fd1e350e6e2e6819900c637e4606813a825317341b280630aea0cec3d687c11072017402c84f7053a211410a8211041e0b5411a8f8501b604a476c839b105513de19d87c10b9a018c06d81291d8231b427b482b9c66204c76d412b80c604ac69e482789560972160c57300120b02412c00905ee10bc0ba83ec85830c0c160828a8a0b0fbc2824823985a0bda410c0631e2e1b14707480180c6392c3628dbe8cb7196c13d47ff89de0faa222c445033d1fe63308dec83e709040f947f78f0606fa3fac36507ea01647ce47e986ca01740b487071f3a1d7c1f783eb07d2135c20d8137131e015a3eec573001210c23dac3690f211ab61b485cd0f21108e02e86ac834b069421147af808234ca3d3c05d05dd10e63af8136827b00242768249087204f405c47a18f7e1cf20eac1d5041d16e61f685b907d51e4e004842f05ee15ac83b911a886310c444a90de8f23002421782f707d215842b58193032e1e1420c41fba1be07ec166478987da1e241f4462f95de10722b2c573001204ec217835d0c5e261229bc009087213b42b2824901720c8c29b478f853a15cc004805d02d21c2c37f87a31322219a3bfc57300121dfa3c4c3e520d2429410e477f83ba400a3b5c0630012397c61d82f68ea302e484781808e730c8c0c046f7853a1c2c3cc46df81b639c2366c57516ad1af63ed87b08c5b036c76746278c4e15f42c08e668c4f39642bd8e568bcf0b5483345d181b638ba19dc281067504ee27b813a8b831c4c3f4453f8a7e15fc3bf453f9d1215ec3bf451781b639e2021c043208604321bec13709ae11d21a1c0db1c6d08de24282368353036c70e413986ce3012099c3f50c5a3e2205ac79d0f7e1edc2e8837480c704cc06d8063027202d40d4834300b60dde1bb85830b0a366a1bbcd7f0b0236121a1c53f0b061fd20d4c0b5026604e41b381a900b601741a185851a9e34ec14186f6868704e403181330352016c02e80db06ce0ddc69b82830a2e1e420d4c0b50266036c03181390fba01640d485851cea377c3d787b506f906a605a80db00c604cc09c87dd00b239c43cb8ddb053a1e843a840b5826604e41a185830afe02d40d4805b00ba36a46aa8d671a821b3414186c50f4a3e6c6c841a98272036c09983430b0602d42bf8d771cf63b7402c86cd0d7a1ce205ac3430afe02d4099805d00b604e41b381a907621b342f387a50ae2172c313900909d20fbc1f685c10921189e6ac8d4505062b4c27641a98266017402d813906ce359469f8d530d8a0a0c6c7829d0a2e06a46d687cd0f821b7a05ac3430afe160c1b4813301b604e41b380090ed60fd402c86270762179c3a985710f72172c7a68aeb08360fb41f484dd09d210646f3845b049202d2313c6271c6a15c42428b6a8ed7036c09c83671aea352436685e7090a0a0c3d288370ae2190c56882770b9619e46bc829702b635ea35ec29d03510d0e099806302721dac1a1805b00ba35746c287890af60a7435e8d8286871dac09980db00c604e46b68eb90f4e15ec0db8eb706861e94366476b8272018c06d813306ee0d9c141876b00b601746ae8789053a145c3cc8d891f6a1efc36f476b8272018c06d813306ee12147388d6d0f4e0fd414e83750f7e1e6235ec5e70f310dde716805b1a9506a638887a5132504ce1b383770b0a160c38587a30df61d040d480db02721e4c14182770d7a366c74e8ecf029a04cc07246bd86ce) (ReplayFast.packedGroup 6 0x15ac2b090f9042a0fbc03e800b0c62008c01080a30d962ca45d946cb8016008c1b286af1eba2cac5948c668d5f2ca463240a386ba0d64100817509ae0d9435786cb17fe312c1f8816905aa0bbc7b282131fa208d4051802b005a3f7a365c365032e06440ca82ef0df63ddc595819f1806313c016802f02d2256a357c17506330d9418c4631845e18c40ba82150d5e1b2c45bc3651f291b2e2948c808d5f05d41b2821506330c645da46318d5e2edc59486308d5f05d436584ef05de05d41b283b319661abc65e46cb82ea1b2c318c2450c611b2e2948c908c630d4c2b5835d0696084c365884882ef06440c9814306d215ac2b090f906ca085416c8177176a2ea45d9805d06333d6c1448bac82ef0fbc1f6842f08362cfc0bb428d8c620c620bbc5670ac20da4246835906a60a346408c37050212140bb8c5490df183435b486d87de0bba435c895186d219e0ba82ee90cb43f45e083b3195d218e26b82d5007d0dbe0cb819506dd1ef63e087bd0f7e1e943e5857104f21a6432247938afe1e4a430c1fd0b8921760e581d10036082a42dc57f152120fe00d82aa88c3118441f41f9843e07e40d842eb860a05920c6c18d031626a44d58693135907c60f882ea90b3076463481a0826f017409b4751848e1d4242bc017221920b60ee882c9097164430c419b87d2092405c80b70c36083c00c80770335212630e861b0b12401a41fc27101a920ce2bf87ae8ed315ec3b442c784b6401412e82c70afa1a32417c57707d611ec23e850f105b13041c9482b8a0e13042958362904320841c5482595b640741f64823a14a101408c83ec90430e34852847a90270e2c1c484c12185117e22f80d8900f36fc02c8d5089ef160c27b480186ce1c2a39fc3670e7d19962ba86648ff3036c73a43398c6a0ce238cc5950e3104862bd81208fd3004440342ad938a0ab2028c00d01a200640284287881e0a1a1a6c5cb1d790cd6268833484870f341cf4207848a421a023c34d040e011c121831f151d1f6621983ec8f6b440430b4751847a0a4a33ad02d132d02d611a80b4849f007c12784370ea1151611390ae849709ec2a2819e8487166400f824320ea19d412544318b2610c23d7c573049210dc107861907d209b45c247ad885e409a160c013058119ae00f866a8f2f3eb41b840398afe00e20d2c58f03491e562c781f706191e4e0fe800f0365092e10382430496422a3c8c229042217fc2fe840b018d1e3e02e877f82d20a7432d4431804210c23b4c62b0b7d1ba67da86e8817f001c05f46b387da1acc30a415186ca05423aac6790b891cf614e8b3a8e2b1304339424b8552092c0e846ed8dd61bb4353470386ca1f62332c66506aa070c28580c68ccb08bc33240398b1e00e22d3c5cb0b4d1b7600490bd048a165410981d1063e0ba217cc2db05f11b1629786b58c5641320f3c22d05be084205fc1c3081e08c405f81e68d5b0a7c2704697842a07560ea82108d1718ac2e14681845a084418085fc8ccb103c301456586ca1be22abc1db08890f8e1f18f7a888b11147bd82d50422084c10a8235033e3ec45c644458f3e1e747a58f77088a2e321becf8f06fa1e3229fc16910cd14de07f80f889ef001c27b451d845242ba20bc22f082d05de01380ff02ed13de27b822906a60d6482745058a1617ea09bc169026d13de00382292195138e11481b488e3102c27183ea88730024003868a885b147463c442385ba2eaa1f0c05d02d20f8438343f180ba05a421c870687c31d2c07d43c38e061a021dcc2e9007d0e6e3d28a8a86fb1c441f1403996f207b40d9803903610b3628984188583432411385ae857f0a7c3cc410d88e215e205ac29d1ebd0106031810d008202d4712410d816a018c020810d046f036c73b41298f3a1edc568410d808202d4031810d1d4615ec2bf8ea50e6e3a12086c041016a018c2ba857302523a94622810d1d0904a62ce83690b9a161c02080b500c6121414181330252358a020c041016a002421782f707da13ac62441ef86ca151a094c007044e442c16a82790f461d143df80eb0a0a0dd2020c129008202d41b28e290fba36d42ba8573188a13dc70f413b85060d940654129808202d424281290a7e0cec3e0813a8253010408684850fba02d42ba857303de31140948dca83df010408680b506d21e44744410d8506121405a83330e7a08dc3e088390e8a0edc1dc83bb06ea190c7c480e901d6140c15f810d07f61f6c3aa40418fba010416081ef008217341b487910b3a17340048565104507be0f787dd00820b0605a83651b6a389c02e857f0f5a387a0f7c0410b9a0da43c887dd00120d9417b8bf5084630a2020c5cd06d21e44020413b8ae6002409d8374825301740944041890a02d43ee812900ba01046e5412986ca1bec7b181ee82030d9436e40b5820204a42c182c100c60a7405a80db0f36398476b8745059a12141418f891c1e1a5c6d140b582020b04031837d016a036c719437d82020a74160836506fa1e6c235870b00c6017473286b51b7d0df605a81008253018c1608101025238fc14e80db1d6a0b343fc42c182020b0406d812900120df463282f686fb04a406d82c100120df429b8bff05ed0df61b2878e85e70a7456042cd86ca01740b487e90e0e0bcc3a580df01e902d614e8365090a0a0c545813d016a1e62160c5830f69)) (q (ReplayFast.packedGroup 6 0x84c0ba824506ca08d41f4841b12d602cc0148c0300ae319a059c0b50051028e11a880c8127003405187a6811f065c0c880b3000a16ba043c14d10e100a6064809318a605044b58bf90052021c5ea83f518b6023c2c184e30ace15840078c23091a2ec405e8960811f312c0438bd500520504049856703261584611848d051207ec4b04087812600a41f7896b17f205046298567032e06440c98561010e308c246811d042a25846258289203e29fc3bb808f22650d8620d8b28805305040498c530ace15840ca8c23091a25841b08375007a1f043bc877317aa16bc08e800d18962ec41448c790052272a3b9c09318a625ac5fc83650ee50d860c981951622293406e89e48283024c62984851845028e01e85ae8127065c0c9890f0126016c1e48c488127259c61180a317f20d84049847f02810f2606d84eb07910d861b3889518a9028e6118283011a25a4049847f1846065c0c9819501462ec43f48c5506ce243c0a0c19103261bec38587410f463e2413c8c4905aa0502051cc23011a25a40cb819103260d845ea80bd014621dc624870b01b61e8c570827886c3065c0c98072823b064c0cb87848127308c08e896b05062fe41b0896912ca024c5d88197032601cc2758bd501463122049cc23023a0a0c1b0896b12d225942b3835906a61584593868d012613a436a496997f2065c0c98059121f01cc5ea409383260654515863701250d860c98195114e037c449411d8322064c4b3890f144a29fc4b482d504f21e8c3858361023a036c6244969832229fc0c98a25160a047c624814181b605024b3c2831845259601f82d50506032a4b0c197032606544c0896d01ba25824afc19703260d4c1ae858100e608ca4aecc6b180e0fc4629492989d2416a45bc359032e0d740ca820904060074007804e90d70a0429248679892126463b483f823a1c2a40bc19703260d9c1b280731949203e38e86fa901b0d9c7a881bc8f4f065c0c9800d01051d9e6368709986e05345f246cb80ba0402145cc9105162eda323c5670ad60e3c32346af941e267c0708a12826b04d43ae8f648c8f0f7c4af4631901a1e7a216c27f08590f260c8819302850dbe1b3880e86c306440c98353069605d401f814308f618d417443198e122a2a176c40702ad0a562c78ade85170ed464a423f8e123dca0f5cfab04f1067e619827f18fd04ae1e48fee8163005c00540a3832e064c05e814d12cd024e51480df139d011633d8c62807b0fbc2b5856106d243e40228215007a0da42b383590ad60d741a580b104020aac0518bb51896024c63e829d112a0f7c64083b31595028e1ae83590402065c1a9828b01462ec46278817184625ec095827f005625e2051c35906a60d741a5828b033e2eb47f0897b01b6028c1d9886a833f0d641a582ab06ca06440c9813b176e036c13f829d17663d6c53c811d143d04ee07f86468257064c0ca81d9165626744dc87770f7e3f02058c197032241f41b28215012602c45fc80db18461d9c62440b1832e064483e821501b6028e1b283590322064c1a9819501462ea45fe828b17ea03fc13f8f5b136204744d040a386ca0d640cb819106a6065414580a31766309c07f827f12ba3d6c04789b081470d940cb8191032a01740b487a70e163d6c3bb827f033e2eb4017802d12b5024e1b283590322064c1a98195176a312c5ff80db18520a2c63280ff195205a44d887c11f82266a01ec009000e065c0c88195009e01341b783ab01b63194625803d20fa1e9c5ff403d83a60eac1ac835d040631f41e88b75053a32041b0803c808b0da42b5856121f208541f781910326028c049803f0286083416a8365032e06440958005001a02c44d3813b134e0d641a9835d06962ffc6328c4b18522f6c0b4814d008904ae7ab812b17fe319402e8101185104ae1b4856706b2065c0c883530ac204ec246829503d601746138289090a04aa0f5cbf502ef407c24281768127028c10a83ef02ea04ec0494177a07e0dd209dc365032e065417786fb07563ddc4c3805481270f9409d80a306d215ac2b090f906b20d740bb81eb0126080c176897c83d70da42b5856121f2028c1f2817506ca08541f7835906a60d741a581eb00160034614823f17b507ae1b4856b0ac243e409d8c7d07ca028c0f58c8102ee312c2368b2918ca0c641b0c4990c66321a18ccc4b0f762ffc0b48359032e06441a58aaf107e0a741b04177863205dc2bc431986d215ac2b090f906ca08541f785f7190a05cc2748c8a82ef0da42b5856121f2028c1a9835d02ee08cc03e800b0b12024a0bbc3690ad6158487c80a302760fbc0cb819502ee01541d5886682ef0d641ae912d040504ee1b4856b0ac243e40518cc502ee30a40cb819120fa00344e4834b06a60d741ac8bdb06ca08541f7813b07ca08fe5e786ae827730a401f82d5027505de1b4856b0ac243e41a9835d0146331400682330be217dc00d8215130a0f9401f82d5041a3f742bb81cd03a2074c14b819f047e1dd2051c3690ad6158487c821506a60d740bb817507ca028c11985f70be20c641b283ef0c621b2c899877713122cac0cf81d3116e24a4187911892532fa40378c12916f300c0378bdc8d970d940cb819120fa3d6c45b827f185918c61ac819703220d4c1ae834b17b601bc5ff907d016e31f405a8c4a814705dc1f2817506d2) (ReplayFast.packedGroup 6 0x1264059ca6308361bba049cbf1183a310c0a68130812318d423a408f807e31b43b38131181900fe01e803f002e00541a5835312520ba4109821104c201f6217902a807f01f41a9834b007e24a4174407d89d20d2c02785590dce164c2178615007a15ac1ae902b200e04ac233858d15bd013e01e8567009e023c03e846f058e1b7203ec08f009e00f43ac807c811f0d4c2b0803d0546160436c834b007e0a34174407d807a0a8c2c283530ace0d2c03e82c705d2257c108407d809e00f4151857d06b216141ae820b0ad616048038573048a185c0e590a70425013e1ac834b055600f4151857d0ace1a341a9815b077205d41518573007a15f42b383590d1a15d41a582ab0ce6123c2c2835d040615ac2c09007005212ac0278c8119221054657404f8052065c0ca836706de298c1d5841b00aa186405a828a807b0f24188803d00fa013c2c6856706b21244344876880fb0244059803d081e013c44a808f00fa0d940498be9182604c40a68c3a81270244059803d081e013c44a808f00fa0d941f781f301260eac07b8103032e065440140f7812201f405983ef011e07cc01e840f009e22541b280f702072e945d49079026103de04983ab00fa00a4048804f06ca065c0ca8055001e074c45b90690376106c24780f700ae040c1f040f78166013c44a807d07de2fd45ff8c790eee1efc27140938166023c436807c8123309c03e80b307de023c080403d811e02cc03e83ef007a0404613403d80fa15842b580b3083200f40278895011e0fbc17783ab06ca1bfc7f98f651fa23e742d78005005202440f980f718762fd42c68169074a024c20d802b014903de44a807d005203fc049816903ad024e1d58029032e06440ca80f712b6123c01683a703763f7c2c688b6812302cc1f7808f00fa15ac2b08419012604045d6404f811e02cc03e803d06ca0fbc2b58561009e106402f80930b5e047404886471f3a12145d64091986e2ef409d8c80809f00a4048808f016601f401e8365081e05040fd8583009e06c40d7800f04fa2ef461b870903db03fc383874301c9013e0fd80b3081e05045f28091011e01f41f781d3009e2ef40f98caf092207b40fb8cb6809f01f4059803d06ca159c0cb856b032a108c00783dd009e00646068709026107ee0a08091011e0d641ae8c81061e125424881fb04051256188808f01220504187807d01660fbc0cb819500aa2ef40f98491195d0c46047807d062202ca187c07d0166103c1f78197032a32dc18781d303f6324417781d920da2ef2187c07d17ca07dc0fdc0b300fa00f485741f7805232442b282a50fed0506048808f00fa0d940cb819503f6000c3e0830f0282124437983ab00aa07dc0cb81950052023c03e836500061f343e086f3075601540e986ff1e96125415d841b0f762f0c601907b02611256059807d007a125464d46f380fa31740594423801e216a0a0c423005201f41b2808f0e161e8c379814107662f1c5988bb48de7023c04881fb0923162c059840f0ed9108e04780910166103c0fd87730ad6159c1ef802900fa0d9437f8f4b00061f341ac819703221a240a0826b07662edc5e38b13054a126415d823507c2106c05b8ba8861f01f4059840f07de04045e841fb816601f41b283ef00061f0424882ef00fa0d9438587a31eca1d7405983ef10ca3e7423f856b0ace0f740fd80b300fa00f40148559061e12b4319847b09ae0f943dd8c13144604da187c02908f242cc3198cc70846330a0fdc197032a001c004804e8123023c03e80b307de15ac2b08c6d012210640fd86f318e107ee03e80b318da023c1f78197032a1d7c3d381fb03ee0c3c02a41fb80fa023c1b28029032e065463381fb07561e2c02a47a78166103c43387738b161db631989728ebf01f40478963028107ee047836e812302cc03e803d00be024c04885ae811f05d404782d9134d023e0478175016601f401e805f012616bc82d8090811f05d4059807d007a016c02e819f012616bc0478ba907da191c4da408f80fa067c059803d011d04ee03e80b307de04ec014419f92d6269a0a0c07d10da02ca03ec07d02820f24635414180ba07ea03ec14108363ea403e4141805206440c9819f17c21db40a088950792301c63581690ebd1db603e84d7007e0b5438587a30eda30ca0cfc19f0052064440b88950792301c6358169085e232a0cfc07d09ae00fc16a819703261c2c3d182790f0a067a047c437011d01f603e81fb92d6301a03ec77317c201f42d78029079231ac0b480b3032e06440fd88d110e60f9427488cb195a0264460820d05ba231a0fdc3c918d602344ae82d5007e13a416e8cac80fb0f2463580290ee62f84059808d00fa00346198bbb01fe07ec511895c8ee71e9c6528029079231ac44a8c0702d206440c987730ebf1d7c4504773879231ac44a8773180d1e9e1b387a70792084416a896b12b91e9e05983c918d6016c1b386fb0e4a0fbc10a875f00e11dce02e877281674024059477382621d7e0a68c32826300a4383875f02611d6e07f8169136104c60b4813110c60322271c1d706e912361b2800283f700a40c88195102e223c44a8169180d05061b38365194903260b48ba681670fac2758029032e06441a9834b05d200fc26b83e90426106c11a80b318d632b416e875b180e41f48118c8c81670d2c1a982e9007e))) (q (q (ReplayFast.packedGroup 6 0x1ccc3d148178ae600241d2857300120ea41f6815b07d10d5e1ab834f04661fde2b682108ee71374049476985021da227fc39109620efa0c5c18b09fe1bd23b4c1e30341032602e80c88ea310bc3fb43178a460c5a357c2250ee5037606e86ae8d6715dc35943f78a420fda358c0db0ea103de85e80f6833710dc0cd45b98b12205a2d7c6350b5d142e2c08f92858716243b441f9801e07e2098c2c302610c0618086b08993036c2dc44918992124224bc50b092d1b76156909284af09b412b42f782ea0bda226c2a11e2107362ca80090e32091485781cd0d1e04c4109408b896e022a021c29d053e010a225c29d1ad1110e14082831c7d1106225844d08822db21a0c0190171097e12f84430681193e284852b0125165e4d180f301e2266a18bc64f0dba0c5a1d6c59709560e82154c3ad04f104ae08183ff080a04ac08e83ec854f0aa4153808e904b13a41f346e9920a221422d82648a7f0a0c1408d4a859f017429f41798c6611f209cc53b015e4242062c365076204e43748570817f004c06280bf02f2443a088c2cf0221166e011859b03991aee10886bb0a26214227dc32d2129110e0ec81e31c990dae27d836a862f193c18b43f7872210f420e436b88860dac1fb48239a323bd40ef8ee690430d9c1b28ef28217042c7da824e84bf340412f8cf88dc73b9c77583b11dd10c5e18b86e28dbb1b7424f46b18d62442240bc4c3098a1da2409c57f0f2d20361ff809290070ec4842424f86ce15c2027c427009d01ce2ba8072849b15cc1278437003e09323fec4a70ff7122c049413580b604d2041c0831f6602123fbc593074212441f447ed808215d4345c3b10d162b62215c42b07d11fa60e988568fc7018c00547d384fa0392056c455015919f67f9867c8f7716640f482a703951e9e152830e8463160c60f840f0462443c21b84b30bfd1e5e31a8bae8a6314c40c142f589fe019417a87fa8f171bd43c4c7eb09391dce10f90f5011d1db629982b48e2b132c38a4129850604a45c5476784ee1f4c3fe4079857601e45d5475f8c6611ec23c84dd094a024a3a8c4eb08120ffc20284890126052429d8b28829305240a182ff219d1c9e1fa90b6815b02b42a647098b363da2379c29f16891b763f688688daf050c84881468d3b18641979058808b0a7c022468b891e2ee41b946899f6a1efc3cb8aea8b7315d427585b908f919d632187b7100901ce039847c8c8f091433a87188b7315d4275829308f516be274847a8b1b002400283e5070e0e342ba847909ba02d2249c3eb001218cc7fc807086630cc4249426584ca03522b6c2e90642083a2b5c18f0da50cbe19786e68acf0a0c13c87d301c9158614f869c8ab338cc73b8eb51daa19fc7604543870e0e14003857508f504c618f81308a7b0c0404744f5a24e41c406644e385a2023a25ac26102b11256172808e831f0c2485f40dd81ba270406f8ae881bb038c06e89c28117063c3e8808a892714f40c044918a1e115c04943e188b600fa169c4d305a61a221eec3dd07c226fc07989ba87c303b40778acc87bb29ac4d780f114c9033622680cc87930bec190808e81ef091410985950e320c7c07b42eda056160462b80b305d90ee62448092873f3e640fd8a7487270fa405983ea86c71024081435d80b61f8a1acc5890af61a2a1a9c4cf0697114404943419c76077c720425f83b633ea066c25f01990c460318578861f07047dd80fa85ef13dc00542ef853e3e1a014c47900522082163c0290ea10ad60148812852700a4416428b80522092121c0290725082e014882e83f700a441541f78052208a0f9c029048500e6014803883af00a424941bb80521e220cfc0290b71065e01484f4832b00a41a0419380520bda0a2c02902890646014910682eb00a415a415b805242920a0c029220504ee014908a826300a4844412b8052438a08ec02921c1046601490ee820700a486340f780523f2a06cc029073d02d60148118816700a42b6409380520d8a047c029052501ce0148573075214b45f584790a2212d2038c0290c660fb456d847d0866150a027c3ff07d100fe03b80d880530f24014403d8e161e8c5d54029809e00f40c9819700e600a45f88c7700b600fc65b836712d6024a014c03d0326065c0398071011e013c2b38559007e12b40148191032606543b3888d114203bc45a408f816600fc01e8193032e01cc0388be500b61c2c3bb803f011e01c465e803d06a6158436a897f196616042038603042a4344640901f186d01c601480b3093202d4531841b06ce1c2c01e8193032e01cc04783ed07d240ac26b83ef01ee023c2b083530dae3d94393870b009e159c2ac803f095a064c0818c47199a05340388a570ba615c2081c08f0ac20d4c36b870b020625fc61f41038ab20d2c027808f0dce159c01f84ad0326053409a8a590d2a295a07bcbf312fe2fb205ac08f06a60d2c0ba83b8816700f40c9819700e6067c027803f18da219c1b3808f18f600f43858a63083625fc8158c74811f013c01f803d032e064c039819f011e31b443380b2811f25ac01e8193032e01cc01f8029032202d40b480f70206023c38488a0811f00f40c9819700e6067c05a80f7011e040e014836709320a841f040f7807a064c0cb8073033e013c01f8cb706ce024a05ac029007a064c0cb8073033e013c01f8c0d183a) (ReplayFast.packedGroup 6 0x12ac6d14257968a095614e8d6684830a0c6aa421781b6065a0d5c1ab033a0a046d485811b321e747bb81a3042a1e8c1b2820f099235d462c82168357067414081ab04f1085e1248d3e835700d426481971aea0b746d641a5895601ca0cfc5730492083c2f58618833b15d42b9817d1b5231146c1417d8afe15ec6c2416b9b2219ac6a04125802a104c1c34115898e193a087c3210a790126024845e80ef01dc25d410785963f6a07ec521072212c43c540f99096061a073c57b1fd5027e16c9117086e13b4124813f041e0f8405b409d841e42c42f5826d0f0e12f4119409b86ce026c18780fb0e9e1d2c04f870681370d9c04d87cd0312028404e8f5e81371c4416d809b0381039656d83eb0816024a068c009000e1ca43a2806d0cde039a031c3ab1f41014e01a8f99081211a41f5404d853e0f8a023cae5057500d60268035008e161403182a71d09013601a80470b0a018c153804d039a3ba2026c03500c60a9c02385851c7e036c2be8efd053a2a2c3cf872d1fe63d2c5a281bf0382346c0e9823500c600d40238585054e0a7475a85730012001c07c8ded00ba05a407a80fd03aa013402982570176186420d80a481970a741508eee815b10cc0494037901e00da01ac035036e02b2020c1d10d1e19741a482ae806b02b401a86e1006a043c0564035815a00d414e84e1008e15f43b54035806a011c2be8e26806b032c14080470afa161402080630ae6002414880d101ca0e9c1e583ab06f20dec1028d0d03b210b463c8ac7158a041c46d8ac9053e1ddc24084830e3e128437c80350fde111c3ed83f881cb011c2be80d109561ab475640d1808e15f40318ea28197011c2be8063054e036c76a40ad839a02b403182a71c9502b613f80470b0a0a442be858100c60a9c78b8f15066620e406d85591d2202b478c82b105422e1c42789090ba6151a056c27f00c6011c19988390b023c5c05686410cf2032c78d856b05ba172c48b8f748197011c2c086e504b611bc14686cd0a260faa056c0470b02018c78b85750d821b0c78d86e5051a1ae423782e504b61f1412e4047822a036c02080630012011c0c98eca808f0024023819302d5011e02380ad024a03940688169105e0a0c06d829d15161e7c7a581c1046a084c0ea8fd90356230a056c0e501a20174417828305e60394068805d105e0a0c065816b00820b7405680e501a2017418c882e82d701040318850815b073414b8f13104e1132023c047105e0a0c06d804100c6002420a80ad03263c32092c04100c60a9c77941158082018c00481931d31044e13f876518f102b60cc829101ca03442b9800900ba05a405686fb0e163ddc19b40ad8012230c056817d065a0742088c40b0485041e3cf877104f20db40ce41058ede31e2072c1250082018c0728ef30b0620ca07cc573001210dc05c83310c3903960208063105e3a64023867f0cd63c32068c04100c60a9c70140ad8522230c194817c80af0a7c1be405183b63e0456e4047905a15fc02080630ae6002406d829101ca015c1408ecb1caa014414b829d1e1a1e540e78ff5008e349408882411c0605f43ad40518082018c765857b1e5639541408573000e2b7441e85250f3e1e8c10a821903a63fcc108820f1b2e0c840568d2501f2014421c80d107b604541a7854a81f33b2c701817d02d20174461870a815b076407f8f0d01ea011c0b48e0280af015c056839d102d02b608280090ae60ea4020882d01ca015c1e885750b662dd407c83cd022615fc14880db0502211410a80ad056207c429d8739042102b62b98575008220b402b85b316ea03e40728add07a2211410a879f020a00241d480db0af6001c384859b046a0c9c05682af069e152c0838d71059e011c69d4107808215cc00482190c5a0b3c0238e06820b00242b983a9008220b4072805707a215d42d98b7501f2036c339866d06560414309859a820b0aac1a78105008215ec140852503b2349c1408041000e211429282150432076466c854b015a083a082c57b0082001c7878845042a08641078d8b015a152a07cc297053a0a843848fbd1e21015e41680e50afe0a4406d80410ae600241d383a5094612ac20d81a502260a0407c8297054211347fa8ed11cb634a411a80ff1126011c02b8e0881f320b407280410ae600241d3848f034a0a04232846f094615fc14880db15ba1e7c7f9819f0c4e33f47188c35186203e407d88450a4a0414083802f02d6095410b87ab16162c243f384f3090d067e56e879d1eee1e7c7f9857b008214dc69387d5033e33620d2c57300120e9c232846f095620b4072857f052201040d282b1089a009c020806305022bf45808afb0a9212dc27984870b820f02226c29d089915262b98009074e123c56e85b5085903962bf829101b6010403185730012001c7798eb31c7a0a0c2a48ee7053a2a2c3cf87a31fe63d2c07283a7091e12ac3a480f91df2346407e884d178503963a28e3d079a0f4468c811301fe224c07a883f01c91526020857f1c7a0a0c06d8eb300c63bcc14885750ae600240d285491a32044c07f88930e920ea41d3841b16ea166c11a80570fba37aa3a4c0ff091e12ac77c82a10e922a2a428c1cd1e1919f61b68f5a8b6b074c3cf867d0b6920be02080630012064c72a476785061d9a416c04100c63ca4153c0090325051615381449057)) (q (ReplayFast.packedGroup 6 0x3d2c10882d505ca39cc68386f31cf90b961b282e5195236d2172c365026a123402e8d34859f389c73c86cb1ba5087619781870425036621783ed09ca0fa449485930556036422c83ad0d39008e217802304c208740278277078e0abe15583ec84c310bc2c98bef07da13942318750843b24a42178593043a155415783ad04c20fa2157c42f08ae0fa210ec27720b6087415583cd1d350aae272877284ef10bc2c983a109460fb432783e8843b0eac21782a709ca13743af80931d3e128c1e7821d1a1601147474023804609da0e4c64f07d9008e494842f0b26008c1d287ad098612ac253807d07ce1374155809280fb102c1574023859e01f42178b2903920a9c2c98431004600741f683e909ca13740fa84010ebe024c2518335056205d4102829103e20f741408822859f10bc2c98bef07da0fa40ee84e5055f10040494277885e09dc1f442ab88ba1a7213bc929054e10bc2c982770742115c1f684e503e612443af825d84ba439213bc929085e164c25584a709460fb4327826188b21a7212ec32f0dce18641a48b8484b72e143c383510a95095e1b2903284ab12144ee424183be16a20e7c50f08310726217857b1ffa1ad431581c9039e0cbc3598fd4839f10bc35a81c90af60fb41f48fd503e6195c16141c9885e14bc1f641ab8d0a07fc09041a58a4e10720cfc19f162a2c5c31b8b18833f06940cf8b7e834b18ec31e8b82833f18e45c0419d84d2138a0bec30700fe12d439d416b82c60c2c116860082c3017469c414f8a721b9a091c437033d045e04782c71fad01ce0b08581024615ec0d580730502053c29281db1b16074c2b981e3022e33620a7c07302460a040b0857b035616040a78d8b03b606843b887751e963dac7b9898f0379053e14b812300e605842bd81ab0b02053c14085730ed2068466c81d30619053e3ba8f6b0bce3dca091c07302c215ec0d58281029e05ac0f181db02fa2b743cf879d10760f14091847f1a9a00d42ba8479091e2cd46688d511aae006c0d2417d829e05842bd81ab00e605ac0ed857303a6078c14b817d1b1a335c00e819d054206946c9419d829e05842bd81ab00e605ac0ed857303a6078c6af817d839e1c2400d8cda82d705ac23f81c882d705842bd81ab00e6053c0be83b7050214940d087751ed63dcc3e587770f7e1dc441d8f7706ca15d401a847902d6067401a857508f20eac2428d51091e0a5c1b28bf7095641a43098d5705aa15d41508651170e201434f86c10d7235aa0e4c1610af606ac039814f02fa0edc14081a10eea3dac7b987cb0eee1efc1b2819d86ea190c32282f11f161a6428086cf10be1f6c1fd417d850200d42ba8b3908fe0724140852503421dc43bb87bf167211fc0be908506ca06743358d3d0e1601742648d72833b11fc01a857508f215cc2558023072e355a0bec0350aea11e40b5c16b053a0a846c684ab1b2505ae6af8d63053e12ac225414f80e60a040b0857b03560ec40a7880306e611fc0b5817d03b635320b5c07302c215ec0d583b1029e0dcc23f80350aea05ac0ce81c9891e11e20cec63115b905ae03981610af606ac1d8814f06e611fc4018281052e05ac0bec1a10ee23d340be80350aea11e20bec48f15b105ae2b981d303c6073c00d8cd0829f1e84039c1610af606ac2b98575188a00d41bb836500e60ec40a787b91e9a2b64575848f083611e4377847f0391053e4018d4a80e715cc2ba8161188a15ec0d583771b0201cc2b98575188a053c66a801d0f5901ce2b9857502c231142bd81ab06ee053c66a8d81003a123c0398d7d02fa06946c38b3510860e6c6a5407382c215ec0d583770ae615d4622814f19aa360400e8d5d00e606944218d870f4a0a8429f8276829f15cc2ba8c450776053c3df90851a95053e2b98575188a05ac6be8365006a21040398d81033a123c23c847f029e10340e4cd890a7e1ef20cec3bb06de13246b6805d0cd634da039c035004601cc0d28d5d091e20646c3416b8776077c0228d8702d61e0c0df817d853a35720b5c0350aea3ed43df814f08fe1fb423c84ab1b0105860b08cdf02d636440be819d04ae0dda0bec16119be05ac6c8828103b20954292416b9ace058466f816b02fa072414085251582078c1b28da90afa366a0e4c2ab06ed05f60b5825d02d60a846d7817d048209cc33e417d86ce368c01181a482d706dc12082d5006a15d42b9816b0cd6084c10882af00ba08540cc8d77108a098485682970542072427d86771b5d058612082d502c205f412d8d910f2a0a5c6aa835f109d096e0b0817d1ace090416a829d06be21120b0cd671b52058412d8d9082c310540b0837684b700d466282cf0022161a120c2410f3a3ddc01a825b06ee366c140857d034236a40f181db19be1d646c8425b84821e8c1b2870b099235dc02e816b02c2359c0ce825b053a1a5c41a4241848209e2157c25d00ba0aba12ec377033a36140b08d91059e337c1dd836504b90b3e01a800f1989096e140819c82c3096c6d183b102c20e643e18f63100635520b0c25b1b460ec401a8575091e11e423e850702c10abe2648d7682c311fc1b4831b067a10640b042ab86ca0c646aa425d9aaa1bf4842425b86d216742c3825719be003c01a8c40834b00d40d24257806a15d40ef83bb04ae1e0c3bd8fb50f7e1ecc0a785ab08fe19ec23c87ed1b5e) (ReplayFast.packedGroup 6 0xd941b3834f05f6403c794868d04d50496017836506ce012c79581811e5e085400583ed15b643b41078533023a06540498d97059208647798125000e00d40d8412586ca0d9c7fc8575035e3e9c361810707be3494167888a823b083c1b28367094a3a6479682a103aa04561228f0c805f0ffc202802f016a056c1f640fb8812037606d814880f708845c2402f805e0dfc1c0876d03f60fb2017c0dd07da0aac262811509d61024202811d049a1ea41f7800b0302012c0af80fb06ce00bc107826704d63bf46d082191e7500be1b388ed11b223bc47488f51122228c21e82bd0b4a00bc06f807a823b04741558242823b131400585890589037620285330126128c26384c503e61ea41f7800b0302012c20483e504160b1414880fb07ca0d9c108820f0272099c0a4826b02be3cec6d08e5f01ba3bf207dc3670ade08543c3826b1e7a3cec72f8efd0d860a9a005c181009603ec0058533024a06f40b78409080a0f9405a811d03e611ec2ba82b50022071c1348233069e07120e3c3e50422083c09c826302920d5c2b681c5a17a08020b7c0fb001614cc09281bd02de130c0b641bd89821fea0b7c0fb02de0e1c1c28ac3000a15f410280fb0afa06f2092c00b01f606040258451089e05bc0e28543070a049456184eb0afa0d5c1d7813a838b002c227846307d5002e0c0804b01f6072426184c107da071c655857d09d607cc3d483e90706002c1ab813b04c60714101413b8276083c85883490465071e07d81c90ac6130c26083ed08da13ac3d48181009608741cf80110af2097410281c706ae2dcc09d425d81f60724260856309860fb410e846d09d60e7c00887a90302012c14a835704020d24131813a839303ec1f483ff039109462eb88f2849b128c253808b049a129c251808b084e0e743fe82ab0a85093602782ab07cd06f602581810c8d03ee06c80fb06ca0d9c74c41a783a6111207dc18106ca0d9c07d80d91e5e18cc0de8f0d06ca0d9c0e9829d03aa06fc10a8781187a3dac779827b034e0b742bc8ecb0377036c0dd41bd837a03ec25284a90b32043421481dd812607743af41bd81f60d941b380d90c6606f47868599165215e4765824d1c06418c857824507d201dc12e41bd83a603641b3836503023cbc07d84a507d215bc2c88b291d960fb426b82ab05ba116430a86190db608d435581bd0e22215207dc36506ce03ec06c8f2c81f706041b2836701f6036479740fb81b203ec18e42418aa2094207dc0fb01b209bc0c0804b0ab6158c26184c5200e16242d882f305420902179c36506ce3c3415282f186ce0d9479586d105621b0c490410d806a043207dc18101f614d40cdd0f50dcd03ee1b38365009603640e9848f033614cc21b8429095a380c2ad80fb1e1a16547a340fb81b22f0c15287830e9a03ec0b381691d9632fc06d84eb0286106403f81d4833703641b283671652185430d8ecb0b2a08d478687a702ce05a40cd8e0284bf097c46642e586ce18ba167c89d005624da130c26111010a9e144856884ef00d4005426b84d6254449a85a311c109ae13588dd0b3e237a135c5a50b4224ca130c8890c6e222a12fc8d50c6e235a12ec169119621cc04c88c081bb086406e42518a56090a0c0c1810c6a094426f86b70a264022128c6350302012c2748b56843b0e340ad838a83e7001c01a838a8303065c01a8181191107c6045848b104a0d2c1c4418f831e1b620edc925125a18dc495418189d205ae30683ec81171014406406983b61582025c0d900950196034806500ce23aa034c8af00d2228a036c52b0a660f9a025c5cd06ca0d9c0258ca3194e01b42ae843b159e1004765842b1c060fa41f5900908a2114c22a84631e5e427c6cb816b05ba04447ec808b10fa21cc440887b10e2140c0b884b70d7a0daa045c36706ca329c05e8181115e22cc45088ad02e2022a0c0c36706ca062a088c92310f2019c455406d80da0aac08881808317053472a418180da05b2025c06d080e012c0b6c2ab07d5012e20385810096118c149404b80960e12070c94901c2037c48c82eb1179055e20883d30022055a076c89d0d26227a036c4c3098201b42c08407070901b625184c70982131426184af0aa60d941b3848f094a3a64796821d03e607c404683e90b723ca40c0825100da19ec49a406d86ce0d94765816d07de307c6cb8ca7000219ec44d8945128203b4212843d0ca61f843ef88410fa2062c39483bf005601b2128c67b11a906060c0873904a2084a0f8c1f307da08741b2836703ea3b2c74c8e0302d2131446a84a51e5a16e40f841f38aa607cc10ec36506ce12947968e9909821314261848f17ce132465f80db09d63cbc10582a1043a0ac481682411e5219ec59a8957129e210c35087a5175509061b283670b8a09ac0e9886b1de508761b28367123e247433d86371e5224842f685be83e710dc1b383651d963a642528f2d098a380c0bf81690b7223540f8c67b1e5106ee275820a832719a487540d981b2008a0bacf9f108e090206cc929054e10bc2c98431165209840f9905b09ca07d40c981bb07d203642b184a3066a09dc3af83cd04ba0ac400e8175040a0a441ee81f10506097a0f9c261085e2ca449482a70b2610c40c981bb07da0fa400e84d709ca0fbc06c856304ee1d7c1d581f3043a41648728c1f0be20b3c1b887b90f82)))) (q (q (q (ReplayFast.packedGroup 6 0x2340c188ce803b00bc03d801d06ca0d9c02486ef1e5e2ca476580750c12181416e80ab052e3a6415081e11e5902ae11a836506ce1c0408a407581da029c1248074814f154c0704075805e01ec594802700920d941b3801d1d96033405580bb01da1bbc7978235000215bc701826500ee307c0ca80751e560fb425784d701c624fc46580a711da22c439885d9023e2bc2071c36501de14841b38933119210fc0d28169166502ae0558182819b0d941b3810d088203ac290841d0fc21f943e8871b01c624cc066808d030603d2086c36510f621fc077c43d01de0fda07ac36506ce11040758521012e107446480ef8fc21f4427f40ed86ca0d9c024802f00f600743778f2f16523b2c6538ca3004e10ec2aa845908b612f42008d971e5603ac0768541083a1f9438d80ef096224cc43d80cd011a025c0c188c881df252c44180ef019903b61b2836701da24c41df87cf0fbe1084077c08d03060242076c36506ce1484172841d0d9205543f087d101c624dc0a988ac81d70d941b3893d125e24fc43f84b1077e1f3c3eb87eb0e3603340468183119605c40b4849c803b00741d140e3887a13fa070c07b055d033e024807b005e1bbc1b283671e5e2ca4765845709ca0aac24884cf05ba038401a84730af2033c74c859920463c32070c75f019d037e1e782ae81a3142427284190be6277a024c36500460122052c48905550246441893d012e233a024c40507fe101c204807b005e0fbc1b38b290dde02440af83ed21da139415584af0912012416a82110426038c052807101c225644a484d10c7a1ea4076891880e30cbc307863300e21d7a052c36701c600042b786eb014a22ec459869509fa32ec7a08edb1b4e03443958f58814b0d9c071815b014a1a54181828f128e0b2c06f889c81c7399416e8e32814b0d9c0ad8695128e038c48b404989121bbc594804911de239c47b856d060618f4472404989121bbc59480eb041a0bf4174834706920c8c14782330f5243cc42b83d7009202dc05240ed86ae3f9a075c925125a18f4485829121e6076a052c16f014a098412f8097033d024610a807b0dde2ca4203840906ce046410890ed0ada0bfc18180911b4635446d38d8104fe1b0c48b409186ce02447308ed71dfe053413f88a681230d9c10c8f031d6a024471f40d1916222d421f852105c902961b38e131c1e34f46f08091829a1b0c45d407b886603641f2802f06ca0d9c07680a5081e102c03e8091216605e423b8f2d08fe12442658e550506033c0a481e500f6052c0a382d504f21e743db8ad105863ca203dc28301d601ec3a282eb0f462454488864d1515033e1b283671caa3cb47978d971d96057c0a682dd00f6439c455409186ca0d9c6cb80db1caa057c74c8ecb029a22d406780911e5e0b7445585670e7203bc45040cf86ca0d9c72a80db1d96053474c83ef000211fc24884cd111a03fc0788a8b1a4a03443d140a586ca0d9c06c80ed005e0f940528d25019e00d406d8e551d323b2c1518f2d01ea0a84048847f0ecd03d61b283671e5e0b746928e551d3203fc79682a117561e7c7f980f502d20b6470140cf81b20d9407683671e560f94227802f216605e423e84771e5e3cb428786d101261b0c265894d12aa1934324892103262562052c36506ce0364076802f07ca113c0bd80a5216605e423b8cc51e5e3cb42878f0d053e0bc2052c0d9021a03b41b283671c0600d406d8e991d9605fc0b480cf014a16242bc81cd0c660ac422688c4819f0f9446880d906ca0d9c76582d505ba049c79788a102ba0b040be8210814b03641b380ed06ca3ca4017810d01b605fc74c8e031d9605a446783e511a2146472a844f02f6009c7958ca71946106c00088c70302228427c814d1b2e065425781b911a6188c31087b10dea1c5c3f580cf093602944158baa83732e14138825a8303145426d417b800e00340e7847681db03641f2844f005e1024203840501da022a086c3e505b103b6086848907ae0d4c26883d508ee024423a80db0c661b4421b80d302fe05bc0cd815f06ce04e407688b5114201ec44680ef1d4d05be1b38d5119fe36fc05e826081db0d9c0ad80ed01be251c349894282b7369c0a68eda82730d9c07089571cc619ec72f40ed81da2262070c0e1113d0476443887b0b3e2222086c48903e611da03dc8b5117a192445c4071806a15e2017c365004600bc1b2836702721b6c005804b00e204342c48f29063a156c2b184c3098a106403d826a821b0434120815a821b00bc1b28367021a002c025855b0ac6130426184c50832088408e812584d6171c794411d805e0d941b381811e5e049408e800b00960fbc2b7861f170a178c2e2881b0aea1324429847b1d96135c16e85a682b704e436d84ad00e316442548633094a04347fc807103ba0f9487d4139805e002c0c0836506ce04e429a816f0c3e036487a86e70b22197c33384a5021a3fe403881dd02b6146c1358f2882df0d94011816f0302012c876416f830200bc1b283671e5e40b4092811d0016012c36188f711c6254c49084590f0e18242c48907039606e478641398302047447c817b12b20494017836506ce03643618f2e824b0d94025802f06ce008c795411d86ca008c0178215023a0604092804b042a08440ad852b005e0d941b384eb1e56002c327819508b2365c10c8ef30ada) (ReplayFast.packedGroup 6 0x43e440998b0a0a8a04bc6330afe3302049c3b50089024600090310ca902260008f60810f000433a407b84520752038c1230f5d01b620d817480cf0fac56d82cc80cb18d420c848905162d5a027c0010ef90106319847b052605e201fc70d00030364000402d8c661d7c272847a803f0f9c00ec4290159000604b8001003a0d9c1f4802d007e040c00f82910886182c47d403f805a00741f584dd197e0fa4000836506ce00fc24b90d11042010430085fb042a08b4111822f041a15ec6cb816311fe2294794806718de21d4786866b025d010600e83e921aa007401f8cbf06ca0d9c765802d07d61374000822d045e08346cb81630316229201fc01d197e0d941b38ecb012e3cbc01683eb09ba0fa4109821106aa0b241168d9702c60b74088402d803a0fac1f4802d08a60aac305820f0f0e01042be83d5014a0e12016c0970ad600741f584dd197e0fa41b3803f041e084403884db009e0b240168ed71b4639840328086805b0074016806d0bb2177449c406d803a01b2038c01d06ca0d9c7978f2b0d8600b4036c93b0bb6254a027c015011100fe04b801d197e0d9c10a8041020600fc77f8f411dae3984144901f0eea3dac025c2dd04f100fe00e83eb09ba0d9c1488443007d010604b856b003a32fc000836506ce3cbc7658f2b0d86241c10682dd1259007e2c0850b18ae007c2ff403f8b9a007448689130bae063c48b402d803a23dc12888ea804717fc2fd801f86120422005c0a507d50006020801d067e0d940118367003a32fc11a8fab00023b2c88b8e0300960d941b385950036309460a81d11042074c14b842d1ca9000600f800b06ca008c1b382351f5600b4786859506ca008c00e8cbf222e0fac1b283671c063b2c74c81690002135c23381f5007e196c4678f2d052e03c4339901b111d00b61b2802306ce007465f82351f563b2c88b8e0307d6135c016401f86ca008c1b3801d197e3b2c88b8e03046a3eac1f483eb0a5a10a426b801f00973c34016ce9900021dfa00fc36500460d9c00e8cbf1d96445c70181cd0ebe3a6401f8f2c801700741b28023197e445c036807500160d9c1b28d251d96380c26184c5003e05fc74c84b302d22324439802d117d010600e804f012202644089117046a0d9c65f807b01260014003801507d20fac03a815f0a5a10a4257875f01a602ac025858116860e142bb84cf09a20f540bf8041056215641098497030e05bc09c8071029a22d42cb8317115101c61b380711a7902ae00e80970155024e03d8387071a15cc2ba803508f611e427284c3016a024c22e861881570fa41f5858d015609dc1c640aba162083c1098cbf1022005411980a786920ba2050c01505d9026600e848900e9025e00e9008812b0e4c1c44091803a01de03b807480f713741f540778912196203ac3e907d610a4155404f803a013c24483c703e60e141c380050a21013e027816c80e3098404a825e809308e436b403f800205a4150865a805f143c1dc40218a12143c23b401f86ca0d9c092401d803a01ec01786ef165201241b2801f00ea084c858820f05d201dc18f80211202240c46088fd10ea03cc04b8dce804300bc03d8049003a007c03a836516521bbc10990b105d20c7c1078077004224f443f88cb123602540798dce8043012400e801f00ea0d94107807706ce00840118e028043028404c8872803f007403d801f00e202da00fc01d00f61bbc594804906ca0d9c22d8075017200140108019003e3b2c7978d251d3200fc78682dd053a09ec3cf8f4b037e2d140e981d91e523bcc2bf81b080eb007403d80718056084a00ec249003900ae09f83ec803b012403d836506ce03645948ecb003a380c03a83ed0a6200ac43981691d3100ae017807b003a01d4024836501b20d9c7018b2900560fb429880911d961bbc79782dd08ae0f7c26880c101560d941b380f11d3100ae03d802b09ca0fb2015c01d00ea01ec594818300560654053402b80e201ec5948183003a01d4024836501b20d9c7018d2509a60334060802b125e025c46440c1911e025c44b407588b61532038c07b1652060c024836501b20d9c701801d00ea1534017807b00920d9406c83671c062ca40c18075055e12bc00e8d250dde3cbc76580010122029c60f80cd0182033c46488d50056223c26683ed09ae0b7432d82970c9a01c43388f2c819f0d941b38171012e05a424e892f12821fbc38983bd0b3a167c133893e819b03641b2804906ce01ec0538c1f1e5600bc70180910dde3cbc5948ecb194e328c43d887f10e610f40b480fd0d9243b444540a7805e01ec024836501b20d9c7018091003a34943778f2f16523b2c6538ca3046a365c05e887b10fe21cc21e816901fa13640aa86e910e232c439d90b880eb0074024836706ca0364692802f00f62ca4765843b08b2116c20180911b2e02f443d887f10e6047425883bd0a4205a43c487ce803b01ec00e845701be007422b823500f61bbc594804906ca0d9c7658f2f00ea03842ad855309a20fb406782dd183e02ac0688e0303063a640b480f1111d01d600e845700f60abc1b28367009201ec01786ef1e5e2ca4765801d08ae08d42ad83db07da033c16e8c1f124e3cac13383011296253410685d911e10076013802f00f62ca41b2836701da029c15784af003a24f4498843d077e1f3c3ef8421034a)) (q (ReplayFast.packedGroup 6 0x16540988213003642f416a807f05d243d48408165062a094c30b81cb0da6106c2dd85b10546053c0f681eb0b9607dc0aa8d0883ef01e468e8ebb04460ecc0b48aaa83d73ae4784825d1d11053e7468ebd03d63c2a03fc1cd0b2a32fc03f82b1029e09ba0f6cefb1d0607dc77c82b1008207b475941f780f2097420d8b291d6507c624c8631175505961a383492102217207dc7c10f9a1a2a052c03d0b2a01ba041d007130900160418004803f036c2758b29197e10cc07d84050dae06141a28164800b007c002824b0149007e00f803c80ab1714169805483af017402c8d70834b122c274825f034a07c20dcccdf0b96338a0a7d0af048a17c41098617130a0b8c0a741799c16172c703414399ee172c679411f9a62172c69740a787662ca465f841b07de198a052c245215e42f4053400585da0014098401f8b2a18d4188801e813b165412290bd0af2084c174809d21ea185a037c635037100f60a181d7014a346c6f6811f01b60ac465f807f1e020fbc6c080591d0a01bc1b6803c823f02940eb8ded05e23c0c75a813100123a1416e825d023e0af478041138d22084a052c1d7014a044c6df4143803604c2089c27f022504c612290af0e32081c09882128227091485782151f5620d207bc409197d029617881d701ee044c8008083014a05e406d814282f3020c800807f02873b5c76587231c6504be12290af03ee084a052c2dd00ba04ba041c015081232ac0298f8d07d632fc2c680a508aa020a089c0fd00ba3b6c06d807f997e13ac36e90af00fe050a07bc11301ee075c17880fd00ba35cc158824b02f209be2758adb197e036c20c86dd0a2a050a125ccbf0dba03ea089c0f700b2163c12290af0426085405c82d50eee1e8c12540f783ae09bc6d080f70226336a137c1d701ee04ec72f813b00b242bc10a826f19fd04ee02c819281ef006c2ca8245040e03dc347813a822709140f190af0426085416a826f0226201a00fc2cf09d2007c2d742f1839a065a175c05d03250b965a38478859f165464442cd847217f2165c2d502a50b1604083050a95052602d8800815f02bc0a4416f82de0afa15ec4d70081030e16e812501850ade3198290856b065c02980648563036c2758040855f184c35d41c983920d746b642a785421d82053c233014e084a152c13f06da03d214ac05b00050a4e6f480591af90a3e1d8828e826f0b7409b429187660a3e0688f4d07322efc2a7428b890a049c1ba4285880e4022117c22f06a903b602d80ec82af01f403a400b880e1604008815700160e32036c3b500d908be60f840f18a2070c117827b892e0fca121c4eb165232fc20d86b10486062213bc4d7026901b60368aea84e30ecc34480d2841308240d7426f81721ddc4c44147829a051a135c0350581099e7fe832f0d690906141824084cb172c08a417580b205d20b6c2dd02d9098e09182be84c3016408e425f80ca42ca0b6c16d1ef5097602e82dd0079096e02e82dd0221094613f804a849b3dac0714243891e11da120c2811c7508fe00782f6827b04f45e4827d0fd108c675081391d39000607f800084471b0c784421d846a08a410741f38c9a07cc320421b8e4a03ba0f8c48903e102d602c80b4803f122400f42058aea1e4207dc4eb01f500de2c580368407173403940bf817e08c2021c2b7008508061508108806303fc01841fb8b023f4a0fbc2d5042a07d6140883483e71edc070404d8e221e9402641ed89ae047a0f5c169072907962c08384833b0d640ce82c280cb18d4274806483bf006404f40b5817a0ed40ef911501dd01961f683eb00ca10140f980b508e907861b88375075611fc26a41dd80b203f20edc0d91d9507461418e44839f03646c041c980b6017469b41c787661a220e2c3b30a523eb439f41bf87de0c4a0dec62913bd04f614f813c81fb02e43d1828101fa3dca0dcc311032d01961ff850f080e13a403241a58a6a2d5a0cac2a50ec1064e05c869a816700542048cab07d615f40598388831f0a7408a40f981f2186a0c5c05d0305061e02d818381720afa0b5c18309d2061c0b58338830f13a42bb819720122b6c0c38c57080a01940f981f708e9061e80484e907da15dc308860d0d6e019c2fc820e803f0dfc245801e830732240bfc035032d05760ae80e282fb0a7c086417b81c209fc10d80e282ab05543254179848a3ff418a90e920cd05d605c813881fb0db407e408985420222087c10f21b105ce140808882e30854037416f9f6a0aea0b6c0b90f45058e150813c82bf09fc07e415d843603820adc29d1ce105567a680d082a702e406140378c663f92000c001006d041600081048297000428f4135800204d20a3c00103d904b6000812c827f0004382403d800200f209ec001158104e6000897e81930004064412f800208fa093c0010f79049600086f88247000457b411f80020fc208ec0010ded045600083fc82230004142410d800204f2084c00108d503f60008f5a81eb00040b940f3800220c2078c0010dfd03be00086fa81db000438340eb80021e32071c00110150386000880481bf000440440d3800215c2068c0011f7d000e000800280df000403740cf800220a2066c0011ee1010e25f8042818309fc71a405588c2015205cc0010e15015e0008056816f00040b986c307de2b8c32240ad8eea08d47b581ea8157) (ReplayFast.packedGroup 6 0x28e79f80ed05623b5a048c48506d206dc206880307620cf420d8b2907d20fb426e807b0ad6106418d845908ae0a0c021812705f22dbc5b885cf1dc6016c6d8407b8b0608a417b820f0fee003c11e834f06060822036c7ff0e1e13bc17382af02b1011602d821b1f2d006e0a9847f003601146cb81751c06016408e8e98808b005c2c2838b0756046410a810307de0674043817102ea0a8c045806d00f60afc02b8045034901ee7a180f51e7d01b66d2804519b5006e0a9847f012205d400d858305ee01ec151800f053e028c03680591c11006e00d81db8c6a13a4037c06f03930fb4033886e82eb027c05ac00f0269006e05a801b02ea0afc02b812302f105d67048f3902ea3cda00dc2b10036047405c8230816b058c0c78d60812305c42c2801702060464043819d01160a8c09a83ef042a024405a82bf00ae024c0d2c123028502d60d280f51a5e02d470b41a59c3602d469840918122015c04981b88123024407a8db282e313943ec415382a604a414181c91e5a0ac415181db006a01c40cb81710349054e1418129039207ec00782f7026a080c07681f700b2048c08e8153199220dc3fc8645032e1a6475042039b3a366c2c8818b00de367a0e4c19d039107ee04f806d01da07dc05a8d11056234a20fbcddf05623822036c09f19b23674158801b00d907262c280170256040c04382a303e203b40e481f381b613ac358847683e302440c58db283db08a410882d503d70aa413c86c10f46189486840a3845203a413e81af03a6028c10740e98452288c0a94091854636ba043c58500c9010e141848501c20434043854f01221d041d8804301d1075e254847480db0b6c07887cd102a3d2c03641d19b5e03b477041cf9c72172c71b41cb9b4e062c6d141c99dca062c77041c39dbe3b740c5c6c30b960f6407040ed831603b20b8c00f1b2e3cbc7018123027205c20d2cd971a4a3cbc79481250f0604e47cf821d1e55022e1c6838b07ae022a032c635050a01940d285ae833b101c081419b800e065a0cac3ed09ce099a0c5c7431f11060e1a882fd0d0505c617b8f2a82db034c3df80eb031e13240b68703018a35920b6ce7b1ab61d4c73c416587d2212422c861a82c7367c2e58d9a811f0b1c047820e8037075c00d8d3a827b03c47a5813c82b73ff429c831480db16440364135813e19847ab40f78f061e8c39e40b7842a02da047c213043e0b8c047401f81ee007a08ac0d91c4902961568004800705ac0018db91bea045411780d91bda02946f584850506049c1b988030caa0dd41d58def19d20fbc1ac803702aa07fc0738247045a045a052c00301b202946f640fb8e0603ea08ac003000a37a46f885cb031e372a072c5cb0155032e1f7817080eb01f403a409d85be423203ec4330c5615ec0908359099e0d4c03e850501c901d61f686c504cd000e0b5800300ea0364781809d1e020ac403f8eb51dfe0b7471f85cb0199027606c800500ea3ba4781829f01b238fc3cc81231b0208bc77f85cb021901fe31981fa80eb000c15a800300fe18cc2c88311005b18cc2c88579013a00b42b183ff00e90276244837f00e901fe00280cb013a3bbc7768ef11c76090409c86c30b9604347da80cd03e60b7403f8188813b032c00181151e123c2c09c85cb024603ac6c387a501ee0272098c2b907fe022c15587d8822b0a7c15f874d1f6a032c00181150306062c0b186df0485032e00180a1014b101c65f81c90149027604e8eba814b101c2c083e905ae055c20d8489166e1cfa04ec16d1e150106141804a8007036400280031dd2027478080d905623ad40b58f0305ba18cc7e980350082135c3c7803c813b0364774829f014a027477f40a581b205ac1328f02813b036404e818b1d69027627581c304c6073a001c16b000a027400180a50562058c02e80cb1de2047474640cb813a000c05286330b220c4402084d70562058c00285cb05ba3bb43c78e88814b027431985910af2132406980050d7e3ac40ad8114800702742c886330622000c77d82b1045e3acc0208d7f05ba135c09a8e3c8007001404e86331fa6164418885cd056208bc0e4804100e6000c27281570246158c3cc802d052e1c5204ec09d019604c477c8efb0b963bdc11780a51d662ca420d816f1d0504c6065809d0262059478585cb1e11060e0b7819508362ca40b1416581363a242e58e8c82c70d3475c413182623c2c0b1912d0cca361c0b28ebb02461e8c0b6c1d1009505960aa82470c5615ec23881e7165232fc36a841b08660fbc2fe8157167e06741ed8d1c82c73c1411783b11b0e01640a8414f965216f465f4131813a053c2ba829f026218ac0aa8235048e07043c1868907560b0c1ac82d10d02045a098c09d045e04c45948cbf08360fbc60882631b0505567fe83150866066a0a7c09d045e053c2bc82630405053e11781bb026307240c1409b853e126404d412f80ba05b2065c005013a015c74580cb022902966bf805902d902760028ef11dde02742e58eed000a08bc149824102c63a02001d12d1dd6000c07d409d800a03447408ff31e9a0a9c15d807f86c23ac201ec0d91d09006e02d8dde800b00f4052812f0262006c67480051bd60ecc6e58009048a42f4857821305aa07c46f9819700fe18cc15182e9013a44b41a4863f0465029601e812f048a1b740e680a5000a))) (q (q (ReplayFast.packedGroup 6 0x4a402f806902d634d46b2812f00c6356a034c013000601cc13a8d9d00d2353a039c0130006155c6d2406382aa091c0f38195022e07fc03e405f8b9608bc03982a2805b004c015800300be036409485cb02d6018c69582751a4e00b46818069023d018e00981710056000c02f86a31f6a08bc0ab80e704ea05648158063080e12240f240e78026017c117802b000603640ad86a280bf04a42e5802b01ce017c25e822101ae04cc0a181530252172c009802b19e6017c00180fd00ba34541588cbf027e0fbc681829f0d2e05da0a1c417050d04ce1178d2c81cf004c015800302d6039c0a18cf10af605c4151826719ea069c03e40e7826604a42e580130056000c0b5805d00b233740dc8cd300e60a8c0f3813f01ce0a7c6394133802600ac099415b99b6048c6774159817233b402c8cd882a704a42e5816b037202cc693413f99c208bc69741298252004c015816b000614340c98dd902e2017473f80db056213ac65f8eaf0dae0a7c11c81d4825305ac7158121802600ac397800282230c54192811703fe048434281288057027c2768249086e00ac088413d82fe0b04083410d8f6a043203dd0a10422083c274807b07da1844644413983220b8424a413381fa000a098c0d91c95039e86c906b01cd04a60ad86e70629049e14182ca823b3b1407a8ec8822b10cc27383ec822310dc1a0410f8b963c4a086c20f0c3609b40b2410981b23a42083c197056a00d404940fb8c7e37da07bc0ab01f903b60258d9481cb392c0e38cfa8157362c02c8df68147363402c8df88117064c7274087810a377402c8d6e810b016c0b040778aca0fd410c881d0bc9015602a85c280af102403b404f8512062a016c2a3006a00b2021c437037900ee11e810e80370fd4022401381b2006c11381b704220b0403d82c10afe089c10880130076021200dc0430036013c2c18e61006a065c045404f808615fc2c180350aea006c0cc804f0fe601cc73384c901f638da027c043006a015c2bf85830b0a006c0cb816d009e172c2ea80aa80af161401a801b0332388c2648197053a1fc40848e5c8087006c02b81b7010e39841148043006e083c108829b1cc5021e00d80570b9a021c045809389d218d40e48c888117006c73285cb031e0452043c0170206046404383ef042a03d473240578146006c0458057001e0bdc72c8d551c5203dc09185651b860d0c7ab40578116024c051801b012e015c72c8d0301ca39aa049c01b036e010c0498d0281d3015c021408b8146022c0578215009e173405181da809f006c07483ef07d20fac20d84d7009e39741fa8d5881d3006c07a8d590156025c737801b057e048c0ba8dc6815f07e4007820f0422207c1e481b4815739746ac8e690ea630443e0841b16521c0c71c408b8146006c05583ef07d20fac20d84d7009e4024045404f8272172c361813f1f6a037c07080d1031e0b5457581890f8e3f0c3db8f4b0426084425886a5046a085429181c1009e178414f829904e6168c24f83c30c8102ae05180af015503960e382be815f17340ed40ab8036028c2e6856b011604e42e586c301ea0a947da80df01a2063c10a84d70f8e3f0c7a5820f0422333c1f68adb0bbe08d416a84190836184c37881c1009e1a9c278855b0a2a2bac0c4829f03a6148c2588449035e1b1c083818c8117173472e8d591a0a09c439380a7039e1c0c3e0402f87fe00bc04540a38206067409580170036028c6aa808703e639b471b82dd00b6044471440a38206046410a83ef0256006c07a80a3002e021c0f98e3900b604f41518e6e8147005c0438d588127399c04982a31cd502161a78303030501be113820f04920884160910b010a0b04113910b002616dc17f807a8037006c1608227221601bc042c03b00f700d426481970ad900ee160803504b2442c113801306060bfc0d6803b0f0901be00d8227041e092411084bd22160b0400980d70b6e021426481808037036400d404389ee065c114858302e2055c03d855b1652079c36a91010bf9006e00d80570085019e2758cbf015e2ca202bc57f175e18ac10240438036010c02b404d83be0d6a021c485012e204c02182830396013479f829f021a2a2c3d181750246107a026c0ab0fea05d420f4043812e204c24282830086019c0268175090a0a0c076806f07de32fc0e882631bc901be141848506ea040409380591c3101361fa80e50fea0dd43e0804d02ea386a033c813012e15fc2c481f1057e013434481c710720eac0dc864303fa1d5202bc01b012e204c033806f00ae3cdc15f812302ea381a02bc0571e72172c0c78e9e80af0afc02b812302ea05e2037c16302fa3672033c0170262040a00dc01b00ce01bc048c22904220b54242828303d501be242806f1b423cec14180e502663cf410b8ed480df0da40ed8485050601bc07681c3056232fc1f783750f82049c0268f4480df36a40c58dac80cf019c0ce82291b32083c1088283046a0b5407482ef00b63ccc1588ecc80cf019c7948f3b002e040c08c808707de085407a8f3c80cf019c0cd863509d2021c037406780ce36647988f3502ea04e40918e0480cf04ac081811907de07cc10a8067008a3b7407a8ede80cf36a407a8dac8037006c242817501220a0c09481ed090a0da4051821709d2019c1468da501da3b62051c4850396028c3fa80e51c25) (ReplayFast.packedGroup 6 0xa0c0c540478502011a034c0150189011e00a815c806f00540674029802a03646fc80291bfe034c7da803709d6011c6e64037802a05ac7008ddd05ba03346dd4029805200d415140298052036401280371bee36ec03480b1000501a60148ceb01b200dc6fb8dcd1bf218cc2d689d31bf500de00a80d91bf200a415b8cea805300a46fb80370006025c0344037802a01ac2c580291bee00dc6fe81990c6605ac70082b11bba15e436180fb00ee34e2035c02900d237da01bc03700d337ec06c8df90c660122014c07f0022026400186331bfa00a42be8dfb1b7600540b58e0101c61f2c075877901a63ed436180d91bf20a2463c818b0c8211fc2d282e4805318cc0b58e01005236ec23f804e80c700545734049802a0a3a011c03f002b018c0248079002a008c013807300da01a405f80d9013e028c03580aa80e700540118027033a0142036c06d00f2005477382290422049c724406d8046009c0288023038a01e409880910029018e0cc80a500f20054011802700c6027c1178193010e01b400f80aa80db008c06c8027013e01e40cc80a5002a08bc051806b814e021a031c0230332029403c8015004e027c1178dbb03ba353202fc2c10149012602f8014805b08341f483ed0be203e200ac015005a04f4052402d8046009c04f801500da00b400a8079056a04f47248df71d7e0bac001402d802a008c013809f027a000c06c801500f2008c0cb84e90c6a402403d803507da2ebc1f7821508362cfc1598f14802b01e400a802d00e603640318023004e027c053801f009100b601d81150059005608d803b002a01e4011802701b2027c03185c900ba0714024c079021e3c3a00ac023023600ec00a85cb00f201247768027013e172402e808a8093008c03c811b007600542e58027013e17240cc81030232032c0244015823601e40118027013e00ec7928e0100ba01f400a8d9501de020405e814d0e4a000c10c806a810301e40118027013e38041b181030232032c6ca403b848a42f4089803a80f3008c03c81d90502216405681a0802b027c25e82210812005406b843480f3004c034c023004e014604f800280933bb41b18d90807702948578245042605042ca87b504a5008e01d80230a8a0292011c02302d601a4041816b004601a401d8051001a04d42e4817101820b040018079009201cc02e809a809313ac65f80db009101e6040803b004601a4028800d02d604d406082c100060a8c02b80d900c608443fb82d51652106c03e80791e461cdc788408180d200ec0b5802300a2003409a85c9013a08ac84690b105fe01cc11a808100ba05a407340c182d6008c034803b00a2003409a85c9099201cc02e8169018208ac84690b105fe08d404080e781e202ec3b140c182d6008c034803b00a2003409a85c9099201cc02e87f7044e000c04dc19300f9020e74b85cb1d2901f672785cb1ca501ce76485cb1d8901a6117803a80c73c6c2e58f1680ab08ec28e90af048a00b4109855508660504041403b80aa00ec02fc51d014900ee02a80230076027c66b8ceb00b233ec0c980e9000500ee02a823f0056000c011800b01ee015411f8003004605ac01d80d901fa021c0518b29197e017c20d83ef1822363a02fc059029e37ea02ac171004605ac01680550056000c02f85cb1c0207746ca405f80aa00ac001802302d605c40168d911bfa01640454055804605ac0b8802d00a203640ba806300be36446fe8f171e1e01640a883ab07623c742bf8589012e07f402a405f82d605c401680230b96365402880631e2605d402f8e0080c7003c2c2802f0205017e3fa84851ca501460b58d210b96348a016c0a50b2a42bc12282130282043487a86af0f761b9a011c02d0242004c01581290b96008c001816b1c52064c13f85cb0abe017473d8cbf07de0a2a016c013004604a42e5802b000600b4028850d1cb1014601181290b963a72016c02d005604a42e5802301660144009802b0252172c011800302d6359c2af813b1c51014600980030f3614346e181231aa900b6009802b0252172c0118003005a0a7428680511ccd00b675587351c51008e009802b0006008c351805f005a002c06c8735024636fc13a8dbc804705ac016803b00be0364015802300fa1324015817100d2008c0b5802d0076017c06c8063030e01cc0f384eb197e036c83582cd0dad01a6011816b005a00ec02f80d9005601a42f88cbf00fb018c0c380739bc63b5404d8e7880d3008c0b58013005a00ec02f802b0006083c10882350c160b541f684eb00c6061c06082ee80c738541308eac8047018c011860b07d217a4151402380c605ac016803b00be00ac117812900d20fa41f586130592008c039807584f60842039c0130056000c14082150bea07d40d186990d3e1ddc5ca8999024613d2034c069042217dc151406987de002c009800305aa3dcc3d187bf0246381425c837480c7083c10a821305aa004c01581f5000500ee03181ab0076084c858811080c7055401d81ff00e900ee123857b022e08b401d821080bf00ac117802d001604a406c816b00be01a40398d3d1b4a368409780631ae501ce01580d9005a002c117812900be01a40b580731b56350c0318d7904b635a2039c02b01b200b4005822f0252017c0b8806902d601cc04d816f1a7e106c133407380560364016800b045e)) (q (ReplayFast.packedGroup 6 0x3ac40078119002e02da000c00b000e00840b5800900da008c39980d909d632fc59480dd07de106c0b3800d01ea08541078235000200a400f80ab0151008e7da80d91e2e348476281c716523c3c20d8b7701a1008600580d900da027c7b580211a9a05247254021801605ac020800880373b040e38d0e8003000403340198002008200ac0010ead00460008476800f001c01b80110006181c21b802d09d9001e003912d042a008c003840b0422031c00c40078002002c01f8011032e0024003821500460fbc03d801b01b21b8c14080148047008c1f540158002085401285790c66027c429821105aa029c107806d0f7e08bc0cb860702e2055c11e855b0ac612bc06a80c721ae180c1f68b2907de135c233846d0fee0dc4051801501320d3c18182ff0c6e1a1c0cf898314522c8c290843d05e900960008211041e082c24b86050bf9008e1f48075041d006e00584c90af608bc0388076800f002c01f80070023002c074400d802a0394036400b814a002c10b8054801700ec0524009801600246ca400b801a348c0058010801b000462f8f1b13be00a474b80d7001900460088f1306c63bc2008cef100363a5a006c001071e02340068d23004a096477880111ca5003600680571e250036000802320ca003424984eb0036135c7298ec91de2032402e8101037e057a011cf270576106c0118b2900ba3b22004c0090045006e00d8ec9001e0b046ca856501b202b478d401b856206ec26480d91e363c9c24c80cd0142033c03183ab0cf2348c4308f208017002c72940198af64362005c0191e42002c0488f128033078c05f401181b200040088d95011a009c78d80251f1a033c78940119d2e03fc02c80bd01de1c74018803303c63c8406c8f1b07663c4c005c00b00fe02cc76482951b29002e06884eb025600140628e528013016402d8029009a3b22003cee7018a3922002c2d9000500060008121000900060e6802f0002174471d826b00fa3532000c005005e002406d80350002001c68b800b1de21e5c8028eeb00323bba005c0031d620b7402182d904ee35f2003c009001600d400382c100fa335a003c00b000e00d4057822701160112003c00b006a001c0088069015e0854113801b1b1d004627b80691e39001e005800705ee1e4c13e81fd006a004464b81071b22030c79240118f2609f4211821503fa004404b80390036364a008c035192d002e06d80351a1e002c75f801100d23b0c0fe8c968023036c0118661010d002e06d8035000e0a0c135800b00ca3b1476480530316008c23f8011010d00060178001007a09ac2f78002807b0a0c06d8005007a3ac40698d7c807b0a0c0028035007a034c01c82a31b2500f606d84f7020e040c08c83ef042a0472000c02f0012036c003803d0092012c0008d6f00be0bdc762405f8766001407f8035000e1c9c1fa87b90f8214a438f8747216a00cc0e980610fa606ca000c3b3000205d4042400180be13dc0028035000e02e400087a303a606cc13e809301d9017e0028035000e016c0698b7d0001012600480490097198400140498766001401a8c9703a6012201ec005005e036c01a80071dce3afc01e8d8b044e06d413e805f036202ec0e980310e423dac02580951e25017e06d8007058900f6002828301a5002606d80d9000a017c7258e331c7e13dc0048e611cc608040448e6504fa00f202fc283006a073415180d9000a022478c402f839a00ba029c0391d8d00be0028035054603140178e508073022400240098012001c01a823b007206d485d823b0b32051201cc5990071011603e8d8a807b00d400381b5036609a40f48138800b07340028053007a004c0818d5f07de046410a805f008a388201ec07f000e04d419d8002807308940a24005800a1fe400280d9046e06a40048007007a1b7c009805f0072145c1d884850181017e06d8e72807b03140d4400580be001408480d9002605ac712803d00f23aa2002c11b0102023401d80048103017c06c82ad1ba1017e04080831d1e00d4036812500be3582041c081000e01b404186bf026a00a2041c009000e029401c806d0aca00d403482c11ac90206009816b00fe1e940408e8d066638aa040c013006a0b747bd808105463a2a040c2dd1ee501e60408250809342d438f80788077025401d400f801e160c09e803a801f036404180130b0615fc01a85750136012478a8f1d1d860274065875d1a3e003c7ab8e930052080409b82bd1e3d012604d858301b2020c00980491e2e01ac7254049806a15d4024409b8b0604f406c8083002615fc78d8f2100da1efc4018e528107161400985831d7e04f478982dd01363922017c2a10105006624c80b0802318cc00c80110fc60e3401784e503ad035e7a6807881a7016c0a340d183e632fa00ac01504a9033e00a82708113005404440cd802a042a065c0150521031600a817a818300542a740bf802a0412058c015029502b600a824e814f005437640a3802a2772050c01501e5027e00a80e2813b005406f409b802a033204cc0150d5102560cb84f70279024600a81ee807f00542038cbf0142445c01f408b82e200440178094810700540b94037850200da040c015049901fe00a80ea80d71214035407d80b6008a03dc01504ad01e600a80d080ef021c011403f810e00fa039c01501c101b600a80d280d7) (q (ReplayFast.packedGroup 3 0x4005816b0012001c00284c9001e005402b8076800b0014000808b001a002c0b58009000e003e04f8f6b001e393c0208ec4801f003c717812d1c75003e03580411d7d0016000808b001a002c0b58009000e13ac65f8b29000a0fbc20d806d1f6a1efc0078189091e0064008801d08fe133426581e11e1e013c724400f801605ac00480d9000e3c5c725806b1e19003600080b5001e0b040578225001a13ac65f808f01ba05c41a38184801b002c000800f058202d403b4001800201bc006400f8992003a006c04700a10006005816b00120364003802100da027c03987cb1eee008c0008d6f1c5e006c3ea8ebf0506) (ReplayFast.packedGroup 0 0x8013008e00ac0014001801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31570 : (runProg 6 (evenMask 217) (s31570,get4 s31570 0) p31570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h58 h69 h74 h75 h85 h89 h101 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s31570 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1036,Z5069,Z1036,Z1036⟩,⟨(R u101 Z1953 101),Z6116,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R Z2784 u117 117),Z7106,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z294 u69 69),Z4023,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u58 (R u25 Z1316 25) 58),Z5241,(R u58 (R u25 Z1316 25) 58),(R u58 (R u25 Z1316 25) 58)⟩,⟨(R u58 Z2152 58),Z6366,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3077,(R Z7307 u75 75),Z3077,Z3077⟩⟩,⟨⟨Z568,Z4391,Z568,Z568⟩,⟨(R u96 Z1549 96),Z5593,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R Z6758 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3320,Z7537,Z3320,Z3320⟩⟩,⟨⟨(R Z773 u75 75),Z4831,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1756,Z5821,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6950,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1124 85),Z5116,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2000 u37 37) u55 55),Z6166,(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨Z2852,(R (R Z7175 u74 74) u75 75),Z2852,Z2852⟩⟩,⟨⟨Z320,Z4123,Z320,Z320⟩,⟨(R u25 Z1376 25),Z5265,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R Z2213 u41 41),Z6448,(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨Z3121,(R Z7361 u75 75),Z3121,Z3121⟩⟩,⟨⟨Z622,Z4507,Z622,Z622⟩,⟨(R u96 Z1600 96),Z5637,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),Z6813,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3355,Z7622,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4908,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u97 97),Z5930,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2646,Z7003,Z2646,Z2646⟩,Z3559⟩⟩,⟨⟨⟨Z176,Z3856,Z176,Z176⟩,⟨(R u85 Z1185 85),Z5143,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2039 48),(R Z6216 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),(R Z7209 u74 74),(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z360,Z4199,Z360,Z360⟩,⟨(R u96 Z1440 96),Z5312,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z6656,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,Z7414,Z3158,Z3158⟩⟩,⟨⟨(R Z665 u69 69),Z4639,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1640 32),Z5694,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2457 48),Z6896,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,Z7790,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4953,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1842,Z6006,Z1842,Z1842⟩,⟨Z2676,(R Z7047 u74 74),Z2676,Z2676⟩,Z3641⟩⟩,⟨⟨⟨Z249,Z3878,Z249,Z249⟩,⟨(R u96 Z1229 96),Z5186,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),(R Z6290 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3032,(R Z7260 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z475,Z4303,Z475,Z475⟩,⟨(R u85 Z1501 85),Z5414,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u101 Z2329 101),Z6729,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3235 u55 55),Z7481,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z720 u74 74),Z4744,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1657 96),Z5743,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),(R Z6922 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3447⟩,⟨⟨Z1001,Z5016,Z1001,Z1001⟩,⟨Z1869,Z6062,Z1869,Z1869⟩,⟨(R Z2756 u50 50),Z7073,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1040,Z5077,Z1040,Z1040⟩,⟨(R u101 Z1957 101),Z6132,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u119 Z2822 119),Z7135,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z298 u69 69),Z4039,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u58 Z1327 58),Z5250,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u105 Z2164 105),Z6396,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3101 u122 122),(R Z7315 u75 75),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z586,Z4423,Z586,Z586⟩,⟨(R u96 Z1560 96),Z5610,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z6765 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3324,Z7559,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4846,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1761 u97 97),Z5841,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6958,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3512⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,⟨(R u85 Z1128 85),Z5124,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u119 (R u101 Z2006 101) 119),(R Z6178 u74 74),(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨Z2866,(R (R Z7183 u74 74) u75 75),Z2866,Z2866⟩⟩,⟨⟨(R Z326 u3 3),Z4143,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1404,Z5272,Z1404,Z1404⟩,⟨(R u105 Z2227 105),Z6546,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3130 u57 57),(R Z7369 u75 75),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z632,Z4535,Z632,Z632⟩,⟨(R u96 Z1604 96),Z5652,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),Z6846,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3378,Z7735,Z3378,Z3378⟩⟩,⟨⟨Z923,Z4916,Z923,Z923⟩,⟨(R Z1817 u97 97),Z5958,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7022,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3614⟩⟩,⟨⟨⟨Z186,Z3862,Z186,Z186⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5147,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2047 48),(R Z6234 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R Z7217 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z375,Z4215,Z375,Z375⟩,⟨(R u96 Z1450 96),Z5346,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z6672,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3166,Z7422,Z3166,Z3166⟩⟩,⟨⟨(R Z670 u69 69),Z4671,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1645 96),Z5702,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),(R Z6902 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3424⟩,⟨⟨Z980,Z4981,Z980,Z980⟩,⟨Z1847,Z6024,Z1847,Z1847⟩,⟨Z2680,(R Z7053 u75 75),Z2680,Z2680⟩,Z3647⟩⟩,⟨⟨⟨Z263,Z3883,Z263,Z263⟩,⟨(R u96 Z1238 96),Z5198,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u105 Z2116 105),Z6300,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3038,(R Z7282 u74 74),Z3038,Z3038⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4331,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1515 u89 89),Z5436,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 (R u101 Z2338 101) 105),Z6734,(R u105 (R u101 Z2338 101) 105),(R u105 (R u101 Z2338 101) 105)⟩,⟨Z3264,Z7492,Z3264,Z3264⟩⟩,⟨⟨Z735,Z4757,Z735,Z735⟩,⟨Z1712,Z5747,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z6930 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3456⟩,⟨⟨Z1017,Z5057,Z1017,Z1017⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6078,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2772,Z7082,Z2772,Z2772⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5091,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1962,Z6136,Z1962,Z1962⟩,⟨(R u119 Z2832 119),Z7143,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z303,Z4063,Z303,Z303⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5257,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2197,Z6414,Z2197,Z2197⟩,⟨Z3107,(R Z7323 u75 75),Z3107,Z3107⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4447,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1575 32),Z5618,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),Z6783,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z7595,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4862,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5869,Z1770,Z1770⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6966,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3842,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1140,Z5132,Z1140,Z1140⟩,⟨(R u101 Z2016 101),(R Z6193 u74 74),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u113 Z2930 113),(R Z7192 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z347 u69 69),Z4159,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5287,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2247 48),Z6580,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3141,Z7398,Z3141,Z3141⟩⟩,⟨⟨(R Z639 u9 9),Z4567,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1608 96),Z5661,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z6883,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3386,Z7754,Z3386,Z3386⟩⟩,⟨⟨(R Z932 u81 81),Z4924,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1821,(R Z5966 u75 75),Z1821,Z1821⟩,⟨Z2667,Z7030,Z2667,Z2667⟩,Z3618⟩⟩,⟨⟨⟨Z190,Z3869,Z190,Z190⟩,⟨(R u119 Z1194 119),Z5167,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2061 112),(R Z6244 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7225 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z380,Z4235,Z380,Z380⟩,⟨(R u96 Z1457 96),Z5360,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),(R Z6714 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u122 122),Z7451,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z678,Z4711,Z678,Z678⟩,⟨(R u96 Z1649 96),Z5707,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),(R Z6908 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3433⟩,⟨⟨(R Z988 u81 81),Z4989,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1854,(R Z6034 u74 74),Z1854,Z1854⟩,⟨Z2742,(R Z7059 u75 75),Z2742,Z2742⟩,Z3654⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3979,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1247 96),Z5217,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2125 105),Z6326,(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨Z3048,(R Z7293 u75 75),Z3048,Z3048⟩⟩,⟨⟨Z522,Z4347,Z522,Z522⟩,⟨(R u32 Z1523 32),Z5508,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,Z6742,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7500,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z739,Z4773,Z739,Z739⟩,⟨(R (R Z1735 u2 2) u50 50),Z5772,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6936,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3489⟩,⟨⟨Z1022,Z5061,Z1022,Z1022⟩,⟨Z1936,Z6094,Z1936,Z1936⟩,⟨Z2776,Z7090,Z2776,Z2776⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5104,Z1114,Z1114⟩,⟨Z1976,Z6150,Z1976,Z1976⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7166,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z310,Z4103,Z310,Z310⟩,⟨(R u25 Z1362 25),Z5261,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,⟨Z3114,(R Z7353 u75 75),Z3114,Z3114⟩⟩,⟨⟨(R Z617 u74 74),Z4467,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1580 32),Z5630,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),Z6796,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7603,Z3337,Z3337⟩⟩,⟨⟨Z883,Z4903,Z883,Z883⟩,⟨(R (R Z1789 u3 3) u51 51),Z5875,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2616 113),Z6995,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3539⟩⟩,⟨⟨⟨Z172,Z3849,Z172,Z172⟩,⟨(R Z1173 u55 55),Z5139,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2022 119),(R Z6200 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u58 Z2959 58),(R Z7201 u74 74),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨(R Z352 u69 69),Z4179,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1425 32),Z5303,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z6596,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3153 u117 117),Z7406,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z651,Z4607,Z651,Z651⟩,⟨(R u32 Z1631 32),Z5679,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2435 112),Z6888,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,Z7768,Z3394,Z3394⟩⟩,⟨⟨Z941,Z4939,Z941,Z941⟩,⟨Z1832,Z5980,Z1832,Z1832⟩,⟨Z2672,(R Z7039 u74 74),Z2672,Z2672⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1216 32),Z5182,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),(R Z6272 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3028,(R Z7252 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z405,Z4255,Z405,Z405⟩,⟨Z1476,Z5369,Z1476,Z1476⟩,⟨Z2305,Z6721,Z2305,Z2305⟩,⟨(R Z3210 u122 122),Z7459,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z695,Z4731,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5720,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),(R Z6916 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3439⟩,⟨⟨Z992,Z5002,Z992,Z992⟩,⟨Z1860,Z6046,Z1860,Z1860⟩,⟨Z2749,(R Z7067 u75 75),Z2749,Z2749⟩,Z3672⟩⟩,⟨⟨⟨Z290,Z4007,Z290,Z290⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5235,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 (R Z2133 u97 97) 105),Z6344,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨Z3052,(R Z7301 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4367,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5586,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),(R Z6750 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7529,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z743,Z4786,Z743,Z743⟩,⟨Z1750,Z5788,Z1750,Z1750⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6944,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3496⟩,⟨⟨Z1027,Z5065,Z1027,Z1027⟩,⟨(R Z1946 u37 37),(R Z6106 u75 75),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2780,Z7098,Z2780,Z2780⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3764,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1037,Z5070,Z1037,Z1037⟩,⟨(R u101 Z1954 101),Z6118,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R Z2785 u117 117),Z7128,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z295 u69 69),Z4027,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u58 (R u25 Z1317 25) 58),Z5242,(R u58 (R u25 Z1317 25) 58),(R u58 (R u25 Z1317 25) 58)⟩,⟨(R u58 Z2155 58),Z6380,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3086,(R Z7310 u75 75),Z3086,Z3086⟩⟩,⟨⟨Z569,Z4399,Z569,Z569⟩,⟨(R u96 Z1556 96),Z5597,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z6759 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3321,Z7538,Z3321,Z3321⟩⟩,⟨⟨Z774,Z4835,Z774,Z774⟩,⟨Z1757,Z5835,Z1757,Z1757⟩,⟨(R u113 Z2555 113),Z6953,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1125 85),Z5117,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2002 u55 55),(R (R Z6170 u74 74) u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2853,(R (R Z7178 u74 74) u75 75),Z2853,Z2853⟩⟩,⟨⟨(R Z321 u3 3),Z4131,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1377,Z5266,Z1377,Z1377⟩,⟨(R u105 Z2217 105),Z6533,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3125,(R Z7364 u75 75),Z3125,Z3125⟩⟩,⟨⟨Z626,Z4519,Z626,Z626⟩,⟨(R u96 Z1601 96),Z5640,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z6817,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,Z7625,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4909,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1813 u97 97),Z5951,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2647,Z7004,Z2647,Z2647⟩,Z3560⟩⟩,⟨⟨⟨Z177,Z3857,Z177,Z177⟩,⟨(R u85 Z1186 85),Z5144,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2041 48),(R Z6226 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R Z7210 u74 74),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z365,Z4203,Z365,Z365⟩,⟨(R u96 Z1444 96),Z5342,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z6666,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u58 Z3163 58),Z7417,(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨(R Z666 u69 69),Z4655,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1642 32),Z5695,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z6899,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3417,Z7796,Z3417,Z3417⟩⟩,⟨⟨Z967,Z4959,Z967,Z967⟩,⟨Z1843,Z6008,Z1843,Z1843⟩,⟨Z2677,(R Z7048 u74 74),Z2677,Z2677⟩,Z3642⟩⟩,⟨⟨⟨Z256,Z3879,Z256,Z256⟩,⟨(R u96 Z1232 96),Z5192,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u105 Z2110 105),(R Z6292 u75 75),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3034,(R Z7263 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z478,Z4307,Z478,Z478⟩,⟨(R u85 Z1506 85),Z5415,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u101 Z2330 101),Z6730,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3236 u55 55),Z7482,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z721,Z4745,Z721,Z721⟩,⟨(R u96 Z1658 96),Z5744,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),(R Z6923 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3452⟩,⟨⟨Z1005,Z5019,Z1005,Z1005⟩,⟨Z1870,Z6064,Z1870,Z1870⟩,⟨(R Z2757 u50 50),Z7076,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3771,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1041,Z5078,Z1041,Z1041⟩,⟨(R u101 Z1958 101),Z6133,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨(R u119 Z2823 119),Z7136,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z299,Z4043,Z299,Z299⟩,⟨(R (R Z1354 u74 74) u89 89),Z5252,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2167 105),Z6398,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3103,(R Z7318 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z588,Z4427,Z588,Z588⟩,⟨(R u96 Z1561 96),Z5612,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z6769 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3325,Z7566,Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4848,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1762 u97 97),Z5852,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2603 113),Z6961,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3514⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,⟨(R u85 Z1129 85),Z5125,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z2007 101),(R Z6180 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u119 Z2867 119),(R (R Z7187 u74 74) u75 75),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z334,Z4147,Z334,Z334⟩,⟨(R (R Z1407 u75 75) u89 89),Z5275,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u105 Z2229 105),Z6552,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R Z3131 u57 57),(R Z7383 u75 75),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z633,Z4543,Z633,Z633⟩,⟨(R u96 Z1605 96),Z5657,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),Z6851,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3380,Z7736,Z3380,Z3380⟩⟩,⟨⟨Z927,Z4919,Z927,Z927⟩,⟨Z1818,Z5960,Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),Z7025,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3615⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨Z1191,Z5152,Z1191,Z1191⟩,⟨(R u48 Z2048 48),(R Z6238 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,(R Z7218 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z377,Z4223,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5353,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z6684,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3167,Z7444,Z3167,Z3167⟩⟩,⟨⟨Z671,Z4679,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),(R Z6903 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3427⟩,⟨⟨(R Z984 u81 81),Z4984,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1848,Z6026,Z1848,Z1848⟩,⟨(R u49 Z2686 49),(R Z7054 u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3649⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3884,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1241 96),Z5202,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2119 105),Z6310,(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨Z3044,(R Z7285 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4335,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),Z5453,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 (R u101 Z2339 101) 105),Z6735,(R u105 (R u101 Z2339 101) 105),(R u105 (R u101 Z2339 101) 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7495,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z736,Z4758,Z736,Z736⟩,⟨Z1723,Z5752,Z1723,Z1723⟩,⟨(R u112 Z2485 112),(R Z6931 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3460⟩,⟨⟨Z1018,Z5058,Z1018,Z1018⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6080,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2773,Z7085,Z2773,Z2773⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5095,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1963,Z6146,Z1963,Z1963⟩,⟨(R u119 Z2833 119),Z7144,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z304,Z4071,Z304,Z304⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5258,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2199,Z6416,Z2199,Z2199⟩,⟨Z3108,(R Z7326 u75 75),Z3108,Z3108⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4455,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),Z6784,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,Z7596,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4863,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1786 u51 51),Z5870,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6969,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3845,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1147,Z5133,Z1147,Z1147⟩,⟨(R u119 (R u101 Z2017 101) 119),(R Z6194 u74 74),(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z7193 u74 74),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R Z348 u69 69),Z4163,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5293,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2248 48),Z6582,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3143,Z7401,Z3143,Z3143⟩⟩,⟨⟨(R Z640 u9 9),Z4575,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1627 32),Z5668,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),(R Z6884 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,Z7757,Z3388,Z3388⟩⟩,⟨⟨(R Z933 u81 81),Z4926,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1822,Z5970,Z1822,Z1822⟩,⟨Z2668,Z7036,Z2668,Z2668⟩,Z3619⟩⟩,⟨⟨⟨Z191,Z3870,Z191,Z191⟩,⟨(R u32 Z1209 32),Z5173,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R Z6254 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7226 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z401,Z4239,Z401,Z401⟩,⟨(R u96 Z1458 96),Z5362,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6716,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3206 u122 122),Z7452,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z679,Z4715,Z679,Z679⟩,⟨(R u96 Z1650 96),Z5712,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2473 112),(R Z6911 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3434⟩,⟨⟨Z989,Z4992,Z989,Z989⟩,⟨Z1857,(R Z6036 u74 74),Z1857,Z1857⟩,⟨Z2743,(R Z7062 u75 75),Z2743,Z2743⟩,Z3656⟩⟩,⟨⟨⟨Z287,Z3983,Z287,Z287⟩,⟨(R u25 Z1255 25),Z5224,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u105 Z2128 105),Z6328,(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3049,(R Z7294 u75 75),Z3049,Z3049⟩⟩,⟨⟨Z531,Z4355,Z531,Z531⟩,⟨(R u32 Z1531 32),Z5537,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z6743,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7522,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z740,Z4774,Z740,Z740⟩,⟨(R (R Z1736 u2 2) u50 50),Z5784,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u113 Z2506 113),Z6937,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨Z1023,Z5062,Z1023,Z1023⟩,⟨Z1941,Z6098,Z1941,Z1941⟩,⟨Z2777,Z7093,Z2777,Z2777⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u21 21),Z5105,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1977,Z6151,Z1977,Z1977⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7172,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z314,Z4111,Z314,Z314⟩,⟨(R u25 Z1371 25),Z5262,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R Z2210 u41 41),Z6442,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3115,(R Z7356 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z618,Z4483,Z618,Z618⟩,⟨(R u32 Z1581 32),Z5633,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),Z6797,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7604,Z3339,Z3339⟩⟩,⟨⟨Z894,Z4904,Z894,Z894⟩,⟨(R (R Z1791 u3 3) u51 51),Z5879,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2617 113),Z6996,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3542⟩⟩,⟨⟨⟨Z173,Z3852,Z173,Z173⟩,⟨(R u85 Z1175 85),Z5140,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2030,(R Z6210 u74 74),Z2030,Z2030⟩,⟨(R u58 Z2962 58),(R Z7202 u74 74),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z353,Z4183,Z353,Z353⟩,⟨(R u32 Z1430 32),Z5304,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),Z6597,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3155 u117 117),Z7409,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z654,Z4615,Z654,Z654⟩,⟨(R u32 Z1632 32),Z5681,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2436 112),Z6891,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,Z7782,Z3395,Z3395⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4940,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,⟨Z2673,(R Z7040 u74 74),Z2673,Z2673⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z5183,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z6274 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3029,(R Z7255 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4263,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1482,Z5370,Z1482,Z1482⟩,⟨Z2311,Z6722,Z2311,Z2311⟩,⟨Z3211,Z7460,Z3211,Z3211⟩⟩,⟨⟨Z697,Z4734,Z697,Z697⟩,⟨(R u96 Z1654 96),Z5727,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),(R Z6917 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3443⟩,⟨⟨Z993,Z5007,Z993,Z993⟩,⟨Z1864,Z6048,Z1864,Z1864⟩,⟨Z2750,Z7068,Z2750,Z2750⟩,Z3675⟩⟩,⟨⟨⟨Z291,Z4011,Z291,Z291⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5236,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6346,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨(R u58 Z3054 58),(R Z7302 u75 75),(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4371,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5588,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),(R Z6751 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3317,Z7530,Z3317,Z3317⟩⟩,⟨⟨Z749,Z4789,Z749,Z749⟩,⟨Z1752,Z5815,Z1752,Z1752⟩,⟨(R u113 Z2549 113),Z6945,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩,⟨⟨Z1029,Z5066,Z1029,Z1029⟩,⟨(R Z1948 u37 37),(R Z6108 u75 75),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2781 u117 117),Z7101,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z5071,Z1038,Z1038⟩,⟨(R u101 Z1955 101),Z6120,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u119 Z2820 119),Z7131,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R Z296 u69 69),Z4031,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1324,Z5245,Z1324,Z1324⟩,⟨(R u58 Z2156 58),Z6382,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3087,(R Z7311 u75 75),Z3087,Z3087⟩⟩,⟨⟨Z573,Z4403,Z573,Z573⟩,⟨(R u96 Z1557 96),Z5601,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),(R Z6763 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,Z7555,Z3322,Z3322⟩⟩,⟨⟨(R Z775 u75 75),Z4839,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1759 u97 97),Z5836,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2558 113),Z6954,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3827,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1126 85),Z5120,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2003 u37 37) u55 55),(R (R Z6172 u74 74) u75 75),(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,⟨(R Z2864 u55 55),(R (R Z7179 u74 74) u75 75),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z322 u3 3),Z4135,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1380,Z5267,Z1380,Z1380⟩,⟨(R u105 Z2218 105),Z6534,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3126 u57 57),(R Z7365 u75 75),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z627,Z4527,Z627,Z627⟩,⟨(R u96 Z1602 96),Z5641,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),Z6839,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,Z7626,Z3372,Z3372⟩⟩,⟨⟨Z920,Z4910,Z920,Z920⟩,⟨(R Z1814 u97 97),Z5954,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2648,Z7007,Z2648,Z2648⟩,Z3561⟩⟩,⟨⟨⟨Z183,Z3860,Z183,Z183⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5145,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2044 48),(R Z6228 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R Z7213 u74 74),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z372,Z4207,Z372,Z372⟩,⟨(R u96 Z1445 96),Z5343,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z6668,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u58 Z3164 58),Z7418,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨(R Z668 u69 69),Z4663,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1643 96),Z5699,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6900,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3418,Z7842,Z3418,Z3418⟩⟩,⟨⟨Z968,Z4969,Z968,Z968⟩,⟨Z1844,Z6012,Z1844,Z1844⟩,⟨Z2678,(R Z7051 u74 74),Z2678,Z2678⟩,Z3644⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,⟨(R u96 Z1235 96),Z5196,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u105 Z2113 105),Z6294,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3035,(R Z7264 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4319,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u85 Z1507 85),Z5416,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u105 (R u101 Z2332 101) 105),(R Z6731 u74 74),(R u105 (R u101 Z2332 101) 105),(R u105 (R u101 Z2332 101) 105)⟩,⟨(R u119 Z3248 119),Z7488,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z723 u74 74),Z4751,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5745,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2482 112),(R Z6926 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3454⟩,⟨⟨Z1015,Z5022,Z1015,Z1015⟩,⟨(R u101 Z1899 101),Z6066,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2759 u50 50),Z7077,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1070 85),Z5083,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1959 101),Z6134,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u119 Z2830 119),Z7139,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,⟨(R (R Z1355 u89 89) u122 122),Z5253,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6410,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3104 u122 122),(R Z7319 u75 75),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z590,Z4435,Z590,Z590⟩,⟨(R u32 Z1573 32),Z5614,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R Z6773 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,Z7588,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4854,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1763 u97 97),Z5862,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2604 113),Z6962,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3515⟩⟩,⟨⟨⟨Z160,Z3831,Z160,Z160⟩,⟨(R u85 Z1130 85),Z5127,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z2014 101),(R Z6182 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u119 Z2872 119),(R Z7188 u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z336,Z4151,Z336,Z336⟩,⟨(R Z1408 u89 89),Z5280,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2240 u75 75),Z6566,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3132,(R Z7386 u75 75),Z3132,Z3132⟩⟩,⟨⟨Z634,Z4547,Z634,Z634⟩,⟨(R u96 Z1606 96),Z5658,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z6869,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,Z7739,Z3384,Z3384⟩⟩,⟨⟨(R Z930 u81 81),Z4920,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1819,(R Z5962 u74 74),Z1819,Z1819⟩,⟨Z2664,Z7026,Z2664,Z2664⟩,Z3616⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,⟨(R u119 Z1192 119),Z5158,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2050 48),(R Z6240 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R Z7221 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z378,Z4227,Z378,Z378⟩,⟨(R u96 Z1452 96),Z5357,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z6686,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u58 Z3176 58),Z7447,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z676,Z4687,Z676,Z676⟩,⟨(R u96 Z1647 96),Z5705,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2468 48),(R Z6904 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3428⟩,⟨⟨(R Z985 u81 81),Z4985,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1852,Z6030,Z1852,Z1852⟩,⟨Z2734,(R Z7055 u75 75),Z2734,Z2734⟩,Z3651⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3885,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1242 96),Z5203,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 Z2121 105),Z6314,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z3046,(R Z7286 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z518,Z4339,Z518,Z518⟩,⟨(R u32 Z1521 32),Z5459,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2340 105),Z6738,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7496,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z737,Z4761,Z737,Z737⟩,⟨(R Z1733 u50 50),Z5764,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2487 112),Z6932,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3465⟩,⟨⟨Z1019,Z5059,Z1019,Z1019⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6082,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2774,Z7086,Z2774,Z2774⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z1969,Z6148,Z1969,Z1969⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7161,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,⟨(R (R Z1359 u74 74) u122 122),Z5259,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2206,Z6426,Z2206,Z2206⟩,⟨Z3109,(R Z7327 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4459,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1578 32),Z5625,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),Z6788,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,Z7599,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4866,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1787 u3 3),Z5871,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6970,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3534⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3847,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1148,Z5137,Z1148,Z1148⟩,⟨(R u101 Z2018 101),(R Z6195 u74 74),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u113 (R u105 Z2936 105) 113),(R Z7196 u74 74),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨(R Z349 u69 69),Z4167,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1419 32),Z5298,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z6584,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3147,Z7402,Z3147,Z3147⟩⟩,⟨⟨(R Z643 u9 9),Z4579,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1628 32),Z5669,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R Z6885 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,Z7758,Z3392,Z3392⟩⟩,⟨⟨(R Z934 u81 81),Z4927,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,Z5974,Z1828,Z1828⟩,⟨Z2670,(R (R Z7037 u74 74) u75 75),Z2670,Z2670⟩,Z3620⟩⟩,⟨⟨⟨Z192,Z3872,Z192,Z192⟩,⟨(R u32 Z1212 32),Z5178,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),(R Z6258 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7248 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4243,Z403,Z403⟩,⟨Z1466,Z5363,Z1466,Z1466⟩,⟨Z2292,Z6717,Z2292,Z2292⟩,⟨(R Z3207 u122 122),Z7455,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z680,Z4723,Z680,Z680⟩,⟨(R u96 Z1651 96),Z5713,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2474 112),(R Z6912 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3436⟩,⟨⟨Z990,Z4994,Z990,Z990⟩,⟨Z1858,(R Z6038 u75 75),Z1858,Z1858⟩,⟨Z2744,(R Z7063 u75 75),Z2744,Z2744⟩,Z3658⟩⟩,⟨⟨⟨Z288,Z3995,Z288,Z288⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5225,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u105 (R Z2130 u97 97) 105),Z6330,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨Z3050,(R Z7297 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4359,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5540,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6746,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7525,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z741,Z4778,Z741,Z741⟩,⟨(R (R Z1737 u2 2) u50 50),Z5785,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u113 Z2508 113),Z6940,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3493⟩,⟨⟨Z1024,Z5063,Z1024,Z1024⟩,⟨Z1943,(R Z6102 u74 74),Z1943,Z1943⟩,⟨Z2778,Z7094,Z2778,Z2778⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1121,Z5110,Z1121,Z1121⟩,⟨(R (R Z1998 u37 37) u55 55),Z6162,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z7173 u74 74) u75 75),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z315,Z4115,Z315,Z315⟩,⟨(R u25 Z1374 25),Z5263,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R Z2211 u41 41),Z6444,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3119,(R Z7357 u75 75),Z3119,Z3119⟩⟩,⟨⟨Z620,Z4487,Z620,Z620⟩,⟨(R u32 Z1582 32),Z5635,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),Z6804,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,Z7618,Z3351,Z3351⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4905,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,Z5883,Z1796,Z1796⟩,⟨Z2628,Z6999,Z2628,Z2628⟩,Z3553⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5141,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2035 48),(R Z6212 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u58 Z2965 58),(R Z7205 u74 74),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z354,Z4187,Z354,Z354⟩,⟨(R u32 Z1431 32),Z5305,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z6598,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3156 u117 117),Z7410,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z656,Z4627,Z656,Z656⟩,⟨(R u32 Z1633 32),Z5684,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2437 112),Z6892,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,Z7786,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4942,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z5994,Z1839,Z1839⟩,⟨Z2674,(R Z7043 u74 74),Z2674,Z2674⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3876,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1219 32),Z5184,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),(R Z6276 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3030,(R Z7256 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z471,Z4275,Z471,Z471⟩,⟨(R u25 Z1485 25),Z5381,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u105 (R u101 Z2326 101) 105),Z6725,(R u105 (R u101 Z2326 101) 105),(R u105 (R u101 Z2326 101) 105)⟩,⟨(R Z3232 u55 55),Z7474,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z718 u74 74),Z4738,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1655 96),Z5733,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),(R Z6918 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3445⟩,⟨⟨Z996,Z5014,Z996,Z996⟩,⟨Z1865,Z6050,Z1865,Z1865⟩,⟨Z2754,Z7069,Z2754,Z2754⟩,Z3677⟩⟩,⟨⟨⟨Z292,Z4015,Z292,Z292⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨(R u105 (R Z2135 u97 97) 105),Z6350,(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨(R u58 Z3055 58),(R Z7305 u75 75),(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z565,Z4375,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5591,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R Z6754 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3318,Z7533,Z3318,Z3318⟩⟩,⟨⟨(R Z771 u75 75),Z4816,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1753,Z5816,Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z6946,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩,⟨⟨Z1031,Z5067,Z1031,Z1031⟩,⟨Z1950,Z6110,Z1950,Z1950⟩,⟨(R Z2782 u117 117),Z7102,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,Z5072,Z1039,Z1039⟩,⟨(R u101 Z1956 101),Z6130,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨(R u119 Z2821 119),Z7132,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z297 u69 69),Z4035,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u58 Z1325 58),Z5247,(R u58 Z1325 58),(R u58 Z1325 58)⟩,⟨(R Z2158 u41 41),Z6394,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R Z3100 u122 122),(R Z7314 u75 75),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z574,Z4415,Z574,Z574⟩,⟨(R u96 Z1559 96),Z5603,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R Z6764 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3323,Z7556,Z3323,Z3323⟩⟩,⟨⟨Z777,Z4843,Z777,Z777⟩,⟨(R Z1760 u97 97),Z5837,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2574 u122 122),Z6957,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3510⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u85 Z1127 85),Z5122,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2004 101),(R Z6174 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2865 u55 55),(R (R Z7182 u74 74) u75 75),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z323 u3 3),Z4139,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1395,Z5269,Z1395,Z1395⟩,⟨(R u105 Z2226 105),Z6535,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3127 u57 57),(R Z7368 u75 75),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z628,Z4531,Z628,Z628⟩,⟨(R u96 Z1603 96),Z5649,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),Z6843,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3375,Z7632,Z3375,Z3375⟩⟩,⟨⟨Z922,Z4911,Z922,Z922⟩,⟨(R Z1815 u97 97),Z5956,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7008,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3613⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5146,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2045 48),(R Z6230 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,(R Z7214 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z374,Z4211,Z374,Z374⟩,⟨(R u96 Z1446 96),Z5345,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z6670,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u58 Z3165 58),Z7421,(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩,⟨⟨(R Z669 u69 69),Z4667,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1644 96),Z5700,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),(R (R Z6901 u74 74) u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3420⟩,⟨⟨Z969,Z4979,Z969,Z969⟩,⟨Z1846,Z6022,Z1846,Z1846⟩,⟨Z2679,(R Z7052 u74 74),Z2679,Z2679⟩,Z3645⟩⟩,⟨⟨⟨Z262,Z3881,Z262,Z262⟩,⟨(R u96 Z1236 96),Z5197,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u105 Z2115 105),Z6298,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z3037,(R Z7278 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4327,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u85 Z1512 85),Z5417,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u101 Z2336 101),Z6733,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3260,Z7491,Z3260,Z3260⟩⟩,⟨⟨Z724,Z4755,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5746,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2483 112),(R Z6927 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3455⟩,⟨⟨Z1016,Z5056,Z1016,Z1016⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6068,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2771,Z7081,Z2771,Z2771⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5089,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u101 Z1960 101),Z6135,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨(R u119 Z2831 119),Z7140,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z302,Z4055,Z302,Z302⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5255,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨Z3105,(R Z7322 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z591,Z4443,Z591,Z591⟩,⟨(R u32 Z1574 32),Z5615,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6780,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3327,Z7592,Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4861,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6965,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3528⟩⟩,⟨⟨⟨Z161,Z3832,Z161,Z161⟩,⟨(R u85 Z1131 85),Z5128,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u119 (R u101 Z2015 101) 119),(R Z6184 u74 74),(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨Z2892,(R Z7189 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z346,Z4155,Z346,Z346⟩,⟨(R (R Z1409 u75 75) u89 89),Z5286,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2242,Z6578,Z2242,Z2242⟩,⟨Z3138,(R Z7397 u75 75),Z3138,Z3138⟩⟩,⟨⟨Z638,Z4559,Z638,Z638⟩,⟨(R u96 Z1607 96),Z5660,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z6876,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,Z7740,Z3385,Z3385⟩⟩,⟨⟨(R Z931 u81 81),Z4921,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1820,(R Z5964 u74 74),Z1820,Z1820⟩,⟨Z2666,Z7029,Z2666,Z2666⟩,Z3617⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u119 Z1193 119),Z5160,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2058 112),(R Z6242 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,(R Z7222 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z379,Z4231,Z379,Z379⟩,⟨(R u96 Z1456 96),Z5359,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z6712,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3182,Z7448,Z3182,Z3182⟩⟩,⟨⟨Z677,Z4699,Z677,Z677⟩,⟨(R u96 Z1648 96),Z5706,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),(R Z6907 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3430⟩,⟨⟨(R Z986 u81 81),Z4988,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1853,Z6032,Z1853,Z1853⟩,⟨Z2736,(R Z7058 u75 75),Z2736,Z2736⟩,Z3652⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3886,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1245 96),Z5211,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 Z2122 105),Z6316,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3047,(R Z7292 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z519,Z4343,Z519,Z519⟩,⟨(R u32 Z1522 32),Z5505,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u101 Z2341 101),Z6739,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7499,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z738,Z4763,Z738,Z738⟩,⟨(R Z1734 u2 2),Z5770,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u49 Z2500 49),Z6933,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3488⟩,⟨⟨Z1021,Z5060,Z1021,Z1021⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨Z2775,Z7089,Z2775,Z2775⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z5100,Z1113,Z1113⟩,⟨Z1970,Z6149,Z1970,Z1970⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7165,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z309,Z4091,Z309,Z309⟩,⟨Z1360,Z5260,Z1360,Z1360⟩,⟨Z2208,Z6428,Z2208,Z2208⟩,⟨Z3113,(R Z7331 u75 75),Z3113,Z3113⟩⟩,⟨⟨(R Z616 u75 75),Z4463,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1579 32),Z5629,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),Z6793,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,Z7600,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4891,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5872,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2615 113),Z6992,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3848,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5138,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 (R u101 Z2019 101) 119),(R Z6198 u74 74),(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R u58 Z2958 58),(R Z7197 u74 74),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R Z350 u69 69),Z4171,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1420 32),Z5300,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),Z6594,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3152 u117 117),Z7405,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z4583,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1629 32),Z5671,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),Z6887,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,Z7761,Z3393,Z3393⟩⟩,⟨⟨Z936,Z4932,Z936,Z936⟩,⟨Z1830,Z5978,Z1830,Z1830⟩,⟨Z2671,(R Z7038 u74 74),Z2671,Z2671⟩,Z3632⟩⟩,⟨⟨⟨Z193,Z3873,Z193,Z193⟩,⟨(R u32 Z1215 32),Z5181,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),(R Z6260 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,(R Z7251 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z404,Z4247,Z404,Z404⟩,⟨(R u25 Z1472 25),Z5368,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3208,Z7456,Z3208,Z3208⟩⟩,⟨⟨Z690,Z4727,Z690,Z690⟩,⟨(R u96 Z1652 96),Z5714,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),(R Z6915 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3437⟩,⟨⟨Z991,Z5001,Z991,Z991⟩,⟨Z1859,Z6042,Z1859,Z1859⟩,⟨Z2748,(R Z7066 u75 75),Z2748,Z2748⟩,Z3660⟩⟩,⟨⟨⟨Z289,Z3999,Z289,Z289⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5230,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6342,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3051,(R Z7298 u75 75),Z3051,Z3051⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4363,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5541,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6747,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7526,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z742,Z4779,Z742,Z742⟩,⟨Z1749,Z5787,Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6941,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨Z1025,Z5064,Z1025,Z1025⟩,⟨(R Z1945 u37 37),(R Z6104 u74 74),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2779,Z7097,Z2779,Z2779⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1122 85),Z5115,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1999 u37 37),Z6164,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2840,(R (R Z7174 u74 74) u75 75),Z2840,Z2840⟩⟩,⟨⟨Z316,Z4119,Z316,Z316⟩,⟨(R u25 Z1375 25),Z5264,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R Z2212 u41 41),Z6446,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3120,(R Z7360 u75 75),Z3120,Z3120⟩⟩,⟨⟨Z621,Z4503,Z621,Z621⟩,⟨(R u96 Z1599 96),Z5636,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),Z6812,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,Z7621,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4906,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1798,(R Z5887 u74 74),Z1798,Z1798⟩,⟨Z2645,Z7000,Z2645,Z2645⟩,Z3555⟩⟩,⟨⟨⟨Z175,Z3855,Z175,Z175⟩,⟨(R u119 Z1181 119),Z5142,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2038 48),(R Z6214 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R Z7206 u74 74),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z359,Z4191,Z359,Z359⟩,⟨(R u32 Z1432 32),Z5306,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6600,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3157 u117 117),Z7413,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z660,Z4635,Z660,Z660⟩,⟨(R u32 Z1636 32),Z5692,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),Z6895,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,Z7789,Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4946,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5996,Z1840,Z1840⟩,⟨Z2675,(R Z7044 u74 74),Z2675,Z2675⟩,Z3639⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,⟨(R u32 Z1221 32),Z5185,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),(R Z6288 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,(R Z7259 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z472,Z4299,Z472,Z472⟩,⟨(R u85 Z1500 85),Z5413,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u105 Z2327 105),Z6726,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3234,Z7478,Z3234,Z3234⟩⟩,⟨⟨(R Z719 u74 74),Z4741,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1656 96),Z5738,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),(R Z6919 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3446⟩,⟨⟨Z999,Z5015,Z999,Z999⟩,⟨Z1866,Z6052,Z1866,Z1866⟩,⟨(R Z2755 u50 50),Z7072,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3680⟩⟩,⟨⟨⟨Z293,Z4019,Z293,Z293⟩,⟨(R u25 Z1315 25),Z5240,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨(R u58 Z3056 58),(R Z7306 u75 75),(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z567,Z4387,Z567,Z567⟩,⟨(R u96 Z1548 96),Z5592,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),(R Z6755 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3319,Z7534,Z3319,Z3319⟩⟩,⟨⟨(R Z772 u75 75),Z4828,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1755,Z5820,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6949,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩,⟨⟨Z1035,Z5068,Z1035,Z1035⟩,⟨(R u101 Z1951 101),Z6114,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R Z2783 u117 117),Z7105,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31570 ok31570)
