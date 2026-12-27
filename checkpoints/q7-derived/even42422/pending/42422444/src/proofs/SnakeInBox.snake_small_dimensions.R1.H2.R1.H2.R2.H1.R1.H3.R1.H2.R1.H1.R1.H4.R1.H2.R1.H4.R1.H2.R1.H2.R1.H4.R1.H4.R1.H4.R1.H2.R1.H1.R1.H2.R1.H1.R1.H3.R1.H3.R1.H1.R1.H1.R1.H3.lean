import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39178 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490065) (lf 90170020102166) (lf 90119)) (node (lf 8191210140627843104910) (lf 8043618164838932889616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117661167575234) (lf 9371909854331165917228) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604059) (lf 882795697723179044) (lf 8523604059) (lf 8523604059))) (node (node (lf 42332338626571) (lf 3408193) (lf 7748515301152875118618) (lf 42332338626571)) (node (lf 1062952877965025444) (lf 7379535382582227583000) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 112713566560397) (lf 9298276005921082507318) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441600868428) (lf 141300398407748) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82208726765350394861289480) (lf 3539313) (lf 137452107808836) (lf 82208726765350394861289480)) (node (lf 3825655833) (lf 9371765730346996776988) (lf 3825655833) (lf 3825655833)) (node (lf 118211795902611) (lf 9372063014101892137072) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982617780) (lf 9002650693891923230728) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7969822190145161576584) (lf 927848738104918074) (lf 9224471024023693590598) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 8043618172535514284062) (lf 12819325103) (lf 12819325103)) (node (lf 5973401685) (lf 725162012908371982) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 108861046964236) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 134150485868566) (lf 1006706695)) (node (lf 160532187676709) (lf 9150666003643397701648) (lf 160532187676709) (lf 160532187676709)) (node (lf 14564270279) (lf 9371864819434403758126) (lf 14564270279) (lf 14564270279)) (node (lf 17114587343) (lf 1318962) (lf 17114587343) (lf 17114587343))) (node (node (lf 86321394720901) (lf 3342663) (lf 11006754852) (lf 86321394720901)) (node (lf 7583703085) (lf 9298275989428408090648) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 9298140900131284402234) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218401956012) (lf 1157559257941311558) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 115459056910483) (lf 3309947) (lf 134154512400466) (lf 115459056910483)) (node (lf 1531963) (lf 8855355975473992138780) (lf 1531963) (lf 1531963)) (node (lf 7852433491) (lf 725164211529007112) (lf 7852433491) (lf 7852433491)) (node (lf 135805995245751) (lf 9002749773083725561864) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87421711769747) (lf 5756068777307456864272) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564861) (lf 8043744273325080887326) (lf 1564861) (lf 1564861)) (node (lf 14564368537) (lf 141296774529038) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 9002686725987477143566) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9740205152083657170950) (lf 3473695) (lf 8707809041183276679190) (lf 9740205152083657170950)) (node (lf 31338833158153) (lf 6641539518842936737816) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416455883) (lf 9371765743541136310324) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105567) (lf 901153) (lf 2105567) (lf 2105567))) (node (node (lf 17043571204107) (lf 3162451) (lf 891802893555384356) (lf 17043571204107)) (node (lf 1378133375436881971) (lf 9150296715071022415900) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 999913480378728590) (lf 9298140910026889052236) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16175177937) (lf 1157554860700041298) (lf 16175177937) (lf 16175177937))) (node (node (lf 30238650327047) (lf 878285499884830736) (lf 107759522054194) (lf 30238650327047)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 48934106587159) (lf 1098966828892192776) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114361) (lf 1098953083654127624) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618172539944263826) (lf 6862891436130552741904) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 67626072629275) (lf 1157554856673509398) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105599) (lf 129751902421006) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1138699) (lf 3457327) (lf 107762474844186) (lf 1138699)) (node (lf 1417261) (lf 6862972505321892069400) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 9372026952319524274228) (lf 59928820162635) (lf 59928820162635)) (node (lf 16174882985) (lf 111061479538738) (lf 16174882985) (lf 16174882985))) (node (node (lf 113810124972175) (lf 3408225) (lf 13153894450) (lf 113810124972175)) (node (lf 134153036562613) (lf 7379481341585722294300) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948559) (lf 9372081009808703979598) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 137449758998638) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118209782210711) (lf 878294296917508126) (lf 137447141654578) (lf 118209782210711)) (node (lf 16980091061) (lf 7822230222052832739358) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068499) (lf 882794047046451212) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067163835) (lf 1098953083654619144) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 17044242358287) (lf 9297870661063897497616) (lf 17044242358287) (lf 17044242358287)) (node (lf 7822338331541218279556) (lf 9371756731943835041836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1126021967331868826) (lf 891797397272313882) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 909805197436993550) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 7748371183765775745046) (lf 1597573)) (node (lf 270365) (lf 8043681215233716191248) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 9150666019036560490540) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376054815) (lf 1157536165915082788) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143965709) (lf 3522881) (lf 8707809043382299934746) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 7527172385566955733016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 8043699252721969889338) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 1126007669787672644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907429036952849055752) (lf 3342709) (lf 13288456262) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 7822257242551085383708) (lf 3825541145) (lf 3825541145)) (node (lf 133605361377491) (lf 88520082333708) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511223) (lf 7231799291609604079624) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 954873085252239432) (lf 9224317903835385970762) (lf 32437673631771)) (node (lf 12819292319) (lf 9371783745845017919518) (lf 12819292319) (lf 12819292319)) (node (lf 5973385289) (lf 9529729038) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672121417788) (lf 9396142092) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4764852231) (lf 3277083) (lf 909809593067388950) (lf 4764852231)) (node (lf 99517413499013) (lf 9372080975723843518480) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270277) (lf 9371873826633658515502) (lf 14564270277) (lf 14564270277)) (node (lf 778329) (lf 13154394180) (lf 778329) (lf 778329))) (node (node (lf 112711552868493) (lf 3539273) (lf 882795691481907236) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 6346391615862070296604) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100948774286038799349235726) (lf 9372026963314640552008) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584210991) (lf 1126008767151816774) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687645) (lf 3416479) (lf 134156257230956) (lf 5704687645)) (node (lf 67624193450011) (lf 9371873816738053865500) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311307530437) (lf 9127862280) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117028513516011702) (lf 107761266884616) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102814874558611) (lf 6641512492847125954576) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105535) (lf 9371927861033094037534) (lf 2105535) (lf 2105535)) (node (lf 1794139) (lf 725164212468531222) (lf 1794139) (lf 1794139)) (node (lf 115457138711701987074490430) (lf 90169483231246) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 92919001325701) (lf 3227941) (lf 9224434968838395494422) (lf 92919001325701)) (node (lf 11879653541) (lf 7600770210677578252312) (lf 11879653541) (lf 11879653541)) (node (lf 120410282221707) (lf 7822320306140008218676) (lf 120410282221707) (lf 120410282221707)) (node (lf 1777825) (lf 16375881844) (lf 1777825) (lf 1777825))) (node (node (lf 25840603766799) (lf 3293523) (lf 7748542328248197529636) (lf 25840603766799)) (node (lf 1482805) (lf 7379454319987958022172) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 9372026965513663807564) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 1157559258746617938) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256632915856673923078) (lf 963877532305375248) (lf 1107994367903711282) (lf 10256632915856673923078)) (node (lf 8389107771) (lf 6862963501421172195358) (lf 8389107771) (lf 8389107771)) (node (lf 47834326425623) (lf 1157562552315494408) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979451) (lf 882780301137838088) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 7895909104260166680592) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 122610245066955) (lf 1107974029086474262) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 137448483930126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1812062219) (lf 3277107) (lf 129752707727386) (lf 1812062219)) (node (lf 59926403915789) (lf 7379508360984463310872) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 7822338321638029361206) (lf 59929625469003) (lf 59929625469003)) (node (lf 16107765928) (lf 17247879218) (lf 16107765928) (lf 16107765928))) (node (node (lf 113811198697611) (lf 3514795) (lf 15838576690) (lf 113811198697611)) (node (lf 1499191) (lf 9371729701549977747484) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 9298140915524447191126) (lf 14027432081) (lf 14027432081)) (node (lf 136905641320629) (lf 1157562559563251828) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870386419859607) (lf 981891931754414110) (lf 9002920942854914785348) (lf 963870386419859607)) (node (lf 1564735) (lf 7379517371482252951582) (lf 1564735) (lf 1564735)) (node (lf 135804116164759) (lf 891789700690919436) (lf 135804116164759) (lf 135804116164759)) (node (lf 138004481663163) (lf 78074720927756) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52228882915343) (lf 7600833256674315042832) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 8043618180232095678508) (lf 1630279) (lf 1630279)) (node (lf 6241869901) (lf 945844442769276954) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 9002956941965119864846) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 106662426919044) (lf 3162391) (lf 9224110709665224228886) (lf 106662426919044)) (node (lf 1319069) (lf 7600977371862391160848) (lf 1319069) (lf 1319069)) (node (lf 99135164195684672269221896) (lf 9372080991117006307372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 105785658223678075989245982) (lf 141298250924068) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 9887797121270329483274) (lf 3227973) (lf 9224470999834437779482) (lf 9887797121270329483274)) (node (lf 11879702671) (lf 8855355973274968883224) (lf 11879702671) (lf 11879702671)) (node (lf 1062962225558880396) (lf 8043708259921224646714) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127639725) (lf 909835985037639750) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6493974569610265067656) (lf 3424633) (lf 115462277578826) (lf 6493974569610265067656)) (node (lf 12416639145) (lf 9150422815860589019164) (lf 12416639145) (lf 12416639145)) (node (lf 8929206034056162730178) (lf 141303753916449) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 9224047651573859532808) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437673615371) (lf 1135019269370642508) (lf 1099008059236008044) (lf 32437673615371)) (node (lf 17114325151) (lf 8043699237328807100446) (lf 17114325151) (lf 17114325151)) (node (lf 5973286937) (lf 882794047180668942) (lf 5973286937) (lf 5973286937)) (node (lf 139105067180221) (lf 76973196328972) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 22541129293831) (lf 3391773) (lf 7453367393773962166294) (lf 22541129293831)) (node (lf 98967590576260) (lf 6715317487938654404632) (lf 98967590576260) (lf 98967590576260)) (node (lf 7969930299079227113608) (lf 9371927869829187059758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 761937) (lf 17248600134) (lf 761937) (lf 761937))) (node (node (lf 112711552966797) (lf 3293515) (lf 90167335862308) (lf 112711552966797)) (node (lf 16174686383) (lf 6862900449926877265948) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 9371873843126332932172) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 1157554860163170378) (lf 8523735119) (lf 8523735119))) (node (node (lf 151738242203676) (lf 3539325) (lf 16509747310) (lf 151738242203676)) (node (lf 138001394393243) (lf 8043744272225569259548) (lf 138001394393243) (lf 138001394393243)) (node (lf 1098997070630109380) (lf 1157532865501102088) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872528070710259515480) (lf 129751499767816) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 102815008776339) (lf 7600743184681767469072) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105533) (lf 9372080983420424912926) (lf 2105533) (lf 2105533)) (node (lf 52232909905995) (lf 10805755926) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099733975230) (lf 738668411596603406) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110511187435657) (lf 3424553) (lf 7305649328194964455450) (lf 110511187435657)) (node (lf 11879653513) (lf 9297870665461944008728) (lf 11879653513) (lf 11879653513)) (node (lf 129207314768011) (lf 9371864822732938641460) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990891) (lf 17248993398) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 3490135) (lf 9224281854147646013476) (lf 43433863667727)) (node (lf 64324987412517) (lf 7527046286976412385308) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 9150548944137946316878) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 141303082762348) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301523) (lf 963877532842246168) (lf 1107996566926999602) (lf 87421443301523)) (node (lf 8389107757) (lf 7600842271570151194654) (lf 8389107757) (lf 8389107757)) (node (lf 103366625961301253300994070) (lf 1157507577001721868) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13946306041455445753914) (lf 9002902895471056437256) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 33537051025421) (lf 6715326490739862650896) (lf 33537051025421) (lf 33537051025421)) (node (lf 178125984563269) (lf 7527082324569524437036) (lf 178125984563269) (lf 178125984563269)) (node (lf 122610245001371) (lf 738678859909857306) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 1107963581577969678) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10403029131) (lf 3424567) (lf 137449289236506) (lf 10403029131)) (node (lf 97318390243469) (lf 8043591147639215128600) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 9150512902146787754038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 141304022384690) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837190414786698) (lf 3342701) (lf 16778215474) (lf 927837190414786698)) (node (lf 11437512784544570728470) (lf 7822230220953321111580) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1728595) (lf 9372062999808240975958) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 630578717978099720) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825410071) (lf 878300894926897196) (lf 9224317900536851087428) (lf 3825410071)) (node (lf 8523341883) (lf 8043600158137004769310) (lf 8523341883) (lf 8523341883)) (node (lf 135804116066455) (lf 1157554856002420748) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034554964132026) (lf 82472767504396) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550765582) (lf 7527055287578597376016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4899528711) (lf 7896125292435443646508) (lf 4899528711) (lf 4899528711)) (node (lf 8389369941) (lf 1157559254988521498) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 1107963581578461198) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 11074117765) (lf 3293463) (lf 111060741341206) (lf 11074117765)) (node (lf 29140078370853) (lf 9371873810140984098832) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 9371756733043346669614) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070879) (lf 1157560355171254308) (lf 14967070879) (lf 14967070879))) (node (node (lf 112709673787531) (lf 3162439) (lf 108862657576996) (lf 112709673787531)) (node (lf 3288719377) (lf 8043744270026546003992) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534087) (lf 8043735281518988918842) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057627309) (lf 1157554859894734918) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 135253487173706) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 7600977378459460927516) (lf 16711622837) (lf 16711622837)) (node (lf 8929206034056095482002) (lf 630578723279699976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204444672215) (lf 738665109035188232) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10404224882845128286218) (lf 1135024766928781398) (lf 1126035154961088622) (lf 10404224882845128286218)) (node (lf 499761) (lf 8043708244528061857822) (lf 499761) (lf 499761)) (node (lf 16711885015) (lf 945844441963970574) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 6051207674188580175886) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 40134926016521) (lf 3522845) (lf 9224263832052555104278) (lf 40134926016521)) (node (lf 1491112) (lf 8043483061248158040088) (lf 1491112) (lf 1491112)) (node (lf 1486237360290627659) (lf 9298276001523035996206) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1056849) (lf 14094180434) (lf 1056849) (lf 1056849))) (node (node (lf 7527046286980976582794) (lf 3490125) (lf 9002893903664964468772) (lf 7527046286980976582794)) (node (lf 11879653521) (lf 7822131141761518780444) (lf 11879653521) (lf 11879653521)) (node (lf 122609439662223) (lf 9298113888429124780108) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132323242064) (lf 1157559258209747018) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 47830836387863) (lf 3441023) (lf 137455463252086) (lf 47830836387863)) (node (lf 1126004373065261210) (lf 9298140883638609985564) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134154915848388) (lf 1157540562082611208) (lf 134154915848388) (lf 134154915848388)) (node (lf 16712130805) (lf 137448081276936) (lf 16712130805) (lf 16712130805))) (node (node (lf 120409073901723) (lf 9371630615761105649680) (lf 120409073901723) (lf 120409073901723)) (node (lf 1450145) (lf 8043618178033072422952) (lf 1450145) (lf 1450145)) (node (lf 67626341195803) (lf 882794047717539862) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056895) (lf 107761669537806) (lf 1056895) (lf 1056895)))) (node (node (node (lf 900803498022609028) (lf 3391789) (lf 738675008666370074) (lf 900803498022609028)) (node (lf 1384585) (lf 7379472332187444281368) (lf 1384585) (lf 1384585)) (node (lf 8634058123378647646346) (lf 9371900851529957670964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 909383) (lf 17249026170) (lf 909383) (lf 909383))) (node (node (lf 81605370723245044522893318) (lf 3539291) (lf 9076743930354720194596) (lf 81605370723245044522893318)) (node (lf 134702591025317) (lf 8855211860285916020764) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 9150666037728258162766) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 1157562559026380908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118208171548823) (lf 900827138327379996) (lf 1108000964973576242) (lf 118208171548823)) (node (lf 12685107357) (lf 9297942726354516951070) (lf 12685107357) (lf 12685107357)) (node (lf 135804250415303) (lf 1157515273583230988) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140459) (lf 9076707886164538376200) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 103364831715482) (lf 7895918111459421437968) (lf 103364831715482) (lf 103364831715482)) (node (lf 112713432342661) (lf 8043591158634331406380) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003407855771) (lf 141297579343898) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 9076680867865308987406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624369291) (lf 3506491) (lf 84669777723418) (lf 13624369291)) (node (lf 130304812884133) (lf 7600878297068635340824) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 9371909859828724056118) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 1157536168062566468) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 3441009) (lf 129755526299716) (lf 9346855575561)) (node (lf 16577454263) (lf 6863008536317934354460) (lf 16577454263) (lf 16577454263)) (node (lf 185823505580115) (lf 9372026973210245202010) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982863572) (lf 78074452492296) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 119307280507017) (lf 1135014320695902262) (lf 9076707920249398837318) (lf 119307280507017)) (node (lf 4228243487) (lf 7527109338470707314718) (lf 4228243487) (lf 4228243487)) (node (lf 9076770979996205891734) (lf 1107974028415385612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084845) (lf 738667312084975628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122606218076303) (lf 7822230214356251344912) (lf 122606218076303) (lf 122606218076303)) (node (lf 12027664488512367419398) (lf 9371864818334892130348) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8389369885) (lf 1157562553523453978) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 84672461881366) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 17314168838) (lf 3522833) (lf 738672805616582678) (lf 17314168838)) (node (lf 8191210140627843072142) (lf 9371783738148436525072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661570228418) (lf 8855419034664868462636) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087583) (lf 1157532867380150308) (lf 6376087583) (lf 6376087583))) (node (node (lf 24740957888523) (lf 3440961) (lf 9224254827052323602458) (lf 24740957888523)) (node (lf 1062946280693858444) (lf 7822257240352062128152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 9372062982216054931510) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868396) (lf 1098986072023400516) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82209907356971112272592904) (lf 3178869) (lf 111063962566726) (lf 82209907356971112272592904)) (node (lf 8120639543) (lf 7379535384781250838556) (lf 8120639543) (lf 8120639543)) (node (lf 133605361361107) (lf 9372081028500401651824) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 6051207670890045292552) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454280) (lf 963877535123947578) (lf 945866979804856394) (lf 972878685320454280)) (node (lf 12819325087) (lf 8855274911780210950174) (lf 12819325087) (lf 12819325087)) (node (lf 5973401673) (lf 725164211931660302) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419804) (lf 111060070252556) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 135249997512726) (lf 1543577607)) (node (lf 99517413531813) (lf 9372026932528314974224) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125705) (lf 8855364992568851546158) (lf 119310502125705) (lf 119310502125705)) (node (lf 14966972575) (lf 2105394) (lf 14966972575) (lf 14966972575))) (node (node (lf 112709673787525) (lf 3424585) (lf 134151425392676) (lf 112709673787525)) (node (lf 3288670225) (lf 9372062965723380514840) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 9371927876426256826426) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930401964) (lf 1107994370789785670) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3557007385) (lf 3342715) (lf 135254024044626) (lf 3557007385)) (node (lf 33539064487963) (lf 9298077833243826683932) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385285) (lf 738678858701897736) (lf 5973385285) (lf 5973385285)) (node (lf 140204310192311) (lf 9076536749378697986056) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421711769739) (lf 5829855753602429288464) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564857) (lf 8855419026968287068190) (lf 1564857) (lf 1564857)) (node (lf 16711885001) (lf 1098966829294845966) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227999) (lf 9076473702282449567758) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 84122371432581) (lf 3490079) (lf 945838392502534166) (lf 84122371432581)) (node (lf 1333096278779002888) (lf 6862900447727854010392) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 129206509478091) (lf 7822257255745224917044) (lf 129206509478091) (lf 129206509478091)) (node (lf 1826977) (lf 1319022) (lf 1826977) (lf 1826977))) (node (node (lf 43431850270731) (lf 3195219) (lf 9002902910864219226148) (lf 43431850270731)) (node (lf 168228903354419) (lf 9297870667660967264284) (lf 168228903354419) (lf 168228903354419)) (node (lf 999913480378695822) (lf 9371927886321861476428) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16175177905) (lf 115459526344786) (lf 16175177905) (lf 16175177905))) (node (node (lf 47830836371463) (lf 878287698908119056) (lf 1062958370958917682) (lf 47830836371463)) (node (lf 4094124085) (lf 6862945487022662680606) (lf 4094124085) (lf 4094124085)) (node (lf 65426915254295) (lf 1157559253780561928) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445854497302812229816) (lf 1107960283043086344) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539944263818) (lf 7379400270195359711248) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630403) (lf 7600842279266732589100) (lf 1630403) (lf 1630403)) (node (lf 104576584825608357357961242) (lf 88520753266710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105597) (lf 9530359822) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1006739467) (lf 3211569) (lf 108861986488346) (lf 1006739467)) (node (lf 26941055082509) (lf 7600842268271616311320) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 9372080995515052818484) (lf 51132458688581) (lf 51132458688581)) (node (lf 16711753897) (lf 141300800766002) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198713999) (lf 3440993) (lf 13288128562) (lf 113811198713999)) (node (lf 134152768102564) (lf 7527055294175667142684) (lf 134152768102564) (lf 134152768102564)) (node (lf 14027448465) (lf 9372026969911710318676) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 141304022384750) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 819742003801809042) (lf 878304192522305566) (lf 7453376426261984362564) (lf 819742003801809042)) (node (lf 12684992669) (lf 7896017198347805163550) (lf 12684992669) (lf 12684992669)) (node (lf 122609976631447) (lf 882782501436162060) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067032763) (lf 9076897037348888281096) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870935) (lf 9371657637358869921808) (lf 34636696870935) (lf 34636696870935)) (node (lf 918844288368394372) (lf 9371765739143089799212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1126021967331803290) (lf 909815645750247450) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3547567) (lf 9076707889463073259534) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 8707601875600417259542) (lf 1204363)) (node (lf 270361) (lf 9150485859658302554128) (lf 270361) (lf 270361)) (node (lf 44535120453641) (lf 9372026947921477763116) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523604047) (lf 945846092506480676) (lf 8523604047) (lf 8523604047))) (node (node (lf 42334217707533) (lf 3547567) (lf 945840591525789722) (lf 42334217707533)) (node (lf 1433647) (lf 7822320290746845429784) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 8855355991966666555450) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873101) (lf 1157562556342026308) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 79724190736521) (lf 3252619) (lf 134153707094086) (lf 79724190736521)) (node (lf 8120639529) (lf 7896044218846057807900) (lf 8120639529) (lf 8120639529)) (node (lf 120410953375891) (lf 1319041) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 675614718278418440) (lf 8121147479) (lf 8121147479))) (node (node (lf 50029859676187) (lf 963880284506996808) (lf 1098989367538335818) (lf 50029859676187)) (node (lf 17114325175) (lf 8043681222930297585694) (lf 17114325175) (lf 17114325175)) (node (lf 8120901717) (lf 10805690382) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 134149814779916) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4764917767) (lf 3293467) (lf 82470754467862) (lf 4764917767)) (node (lf 98967590600869) (lf 5829873772398985314328) (lf 98967590600869) (lf 98967590600869)) (node (lf 13490495625) (lf 9150539919346505515054) (lf 13490495625) (lf 13490495625)) (node (lf 778321) (lf 17248583748) (lf 778321) (lf 778321))) (node (node (lf 95118293049477) (lf 3162443) (lf 891802890870865956) (lf 95118293049477)) (node (lf 11879702701) (lf 6420178592157042720796) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 9372081006510169096264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 1157562556476244038) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 151736094523416) (lf 3441021) (lf 135255768875116) (lf 151736094523416)) (node (lf 67623924949019) (lf 8043735265026314502172) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704738771155) (lf 88519813251080) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371592886) (lf 108860778528776) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407060603027) (lf 6862873421732043227152) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548473) (lf 9150666011339979096094) (lf 1548473) (lf 1548473)) (node (lf 51133398278219) (lf 1157509776696098838) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578889951) (lf 738668407570071566) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 110511187370117) (lf 3260709) (lf 9224470997635414523926) (lf 110511187370117)) (node (lf 12416524453) (lf 7822131139562495524888) (lf 12416524453) (lf 12416524453)) (node (lf 129206375243915) (lf 7822338320538517733428) (lf 129206375243915) (lf 129206375243915)) (node (lf 2105553) (lf 17248977012) (lf 2105553) (lf 2105553))) (node (node (lf 43432789811215) (lf 3342675) (lf 909817292064899108) (lf 43432789811215)) (node (lf 3825639475) (lf 8043537106642709839900) (lf 3825639475) (lf 3825639475)) (node (lf 5436465225) (lf 9298276018015710412876) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 1108000967859552338) (lf 16846332147) (lf 16846332147))) (node (node (lf 10256777031044749778950) (lf 878300893584719896) (lf 1126008766681628722) (lf 10256777031044749778950)) (node (lf 4094074909) (lf 7527046288075924013086) (lf 4094074909) (lf 4094074909)) (node (lf 65426781003799) (lf 725157614727577612) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727731871803) (lf 9076680864566774104072) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1946378253) (lf 8043483056850111528976) (lf 1946378253) (lf 1946378253)) (node (lf 46734412161093) (lf 6715425585324827770924) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003676356819) (lf 1157560354231730198) (lf 138003676356819) (lf 138003676356819)) (node (lf 3187075) (lf 909805195020877838) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033287691) (lf 3309875) (lf 10335666202) (lf 5033287691)) (node (lf 59927477723149) (lf 7527082313574408159256) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710733) (lf 7896125297933001785398) (lf 59928551710733) (lf 59928551710733)) (node (lf 16644636840) (lf 141303619682354) (lf 16644636840) (lf 16644636840))) (node (node (lf 113811198828687) (lf 3539297) (lf 901170) (lf 113811198828687)) (node (lf 31339772796951) (lf 6862999529118679597084) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948553) (lf 9150666042126304673878) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 1126035157578367094) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870386419851410) (lf 878297596123529256) (lf 9076707919149887209540) (lf 963870386419851410)) (node (lf 4228341815) (lf 7527091324072197799966) (lf 4228341815) (lf 4228341815)) (node (lf 135804653068487) (lf 909815644810723340) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134042) (lf 7453124193896525578252) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 52231030431771) (lf 7895981161854204739600) (lf 52231030431771) (lf 52231030431771)) (node (lf 47834058006599) (lf 9371783753541599313964) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369947) (lf 1157540563290570778) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 1062927584767868942) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 9463472261) (lf 3211543) (lf 10066739222) (lf 9463472261)) (node (lf 1319065) (lf 7896125277042280857616) (lf 1319065) (lf 1319065)) (node (lf 12101460473106039095304) (lf 7379508373079091216430) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967070935) (lf 1098968479837356068) (lf 14967070935) (lf 14967070935))) (node (node (lf 9887797121271134789642) (lf 3260741) (lf 9224480007033692536858) (lf 9887797121271134789642)) (node (lf 12819226767) (lf 9298077831044803428376) (lf 12819226767) (lf 12819226767)) (node (lf 1062963875027648652) (lf 8855364999165921312826) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 130307900154029) (lf 1157536168196784198) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674566190327676371080) (lf 3449251) (lf 129755928952906) (lf 7674566190327676371080)) (node (lf 12416639129) (lf 9297996768450533867548) (lf 12416639129) (lf 12416639129)) (node (lf 8043744303020015894674) (lf 141304022384673) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204444672243) (lf 84671522357256) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50029859659787) (lf 963883583041880142) (lf 1126029657402884204) (lf 50029859659787)) (node (lf 516153) (lf 8855355976573503766558) (lf 516153) (lf 516153)) (node (lf 8120901657) (lf 1157532865903755278) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527037) (lf 909804097925365772) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 22541666164743) (lf 3440925) (lf 882787997719232534) (lf 22541666164743)) (node (lf 12282355881) (lf 6862891440528599253016) (lf 12282355881) (lf 12282355881)) (node (lf 1663051) (lf 9150666020136072118318) (lf 1663051) (lf 1663051)) (node (lf 1056861) (lf 13557309514) (lf 1056861) (lf 1056861))) (node (node (lf 6346382602072256233604) (lf 3342667) (lf 1125990074983792676) (lf 6346382602072256233604)) (node (lf 11879686313) (lf 7379409283991684235292) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 7896161338824648720460) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735087) (lf 111061479833674) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 3359103) (lf 16778215534) (lf 1237015)) (node (lf 138001528610971) (lf 9371909845535072895004) (lf 138001528610971) (lf 138001528610971)) (node (lf 118761551708356) (lf 891801246032773128) (lf 118761551708356) (lf 118761551708356)) (node (lf 113643749955258445950812216) (lf 9127706632) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407194820755) (lf 7822104113566684741648) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515697) (lf 6641602578033813061672) (lf 1515697) (lf 1515697)) (node (lf 67626341195859) (lf 17248206870) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153061709118423230) (lf 9076536752677232869390) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 110512261177481) (lf 3457321) (lf 7453223280784909303834) (lf 110512261177481)) (node (lf 1450153) (lf 9371657641756916432920) (lf 1450153) (lf 1450153)) (node (lf 8634058124478226456770) (lf 7822347327737772490804) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925315) (lf 16778215457) (lf 1925315) (lf 1925315))) (node (node (lf 81605370651179753903570950) (lf 3359067) (lf 8707809048879858073636) (lf 81605370651179753903570950)) (node (lf 7852171315) (lf 7600833263271384809500) (lf 7852171315) (lf 7852171315)) (node (lf 7583965261) (lf 9371909873022863589454) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 1157559260491448428) (lf 16846315731) (lf 16846315731))) (node (node (lf 100615582834835) (lf 1135014318682636312) (lf 1126010965704917042) (lf 100615582834835)) (node (lf 8389107741) (lf 8043564129339985739806) (lf 8389107741) (lf 8389107741)) (node (lf 103367511432038939215052822) (lf 725164211797442572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1702428837122097210) (lf 9224263824355973709832) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 51129237069837) (lf 6862900443329807499280) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521434181) (lf 7600869300864496861228) (lf 178126521434181) (lf 178126521434181)) (node (lf 138003676356763) (lf 1157515274522755098) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293443) (lf 7453367389375915655182) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624254603) (lf 3473719) (lf 891797393312727066) (lf 13624254603)) (node (lf 130304007577765) (lf 9297969744653746339864) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 9371873831031705026614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 891820489163980868) (lf 16846250187) (lf 16846250187))) (node (node (lf 927837191354318991) (lf 3285391) (lf 108864805060676) (lf 927837191354318991)) (node (lf 12416639127) (lf 8043591149838238384156) (lf 12416639127) (lf 12416639127)) (node (lf 50033618231379) (lf 9372081014206750490710) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 630578722004631560) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5972893719) (lf 963877534318641198) (lf 1126007667170328644) (lf 5972893719)) (node (lf 4228309039) (lf 9297978755151535980574) (lf 4228309039) (lf 4228309039)) (node (lf 9076798002144061571270) (lf 141296640311308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 84671790792716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87421577519247) (lf 9150368766067990708240) (lf 87421577519247) (lf 87421577519247)) (node (lf 5839118407) (lf 8043699245025388494892) (lf 5839118407) (lf 5839118407)) (node (lf 6241820701) (lf 1107974029354909722) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 1125977980356378638) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 13221601413) (lf 3326231) (lf 115458787917846) (lf 13221601413)) (node (lf 1315079681447624741) (lf 9150566924451595370512) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13490512069) (lf 8855274920576303972398) (lf 13490512069) (lf 13490512069)) (node (lf 14967038159) (lf 1125990077601628196) (lf 14967038159) (lf 14967038159))) (node (node (lf 95118293049483) (lf 3211591) (lf 111061680865316) (lf 95118293049483)) (node (lf 7583703087) (lf 9371909843336049639448) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 9371909862027747311674) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 108862456578118) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403111059) (lf 3187075) (lf 137452510462026) (lf 10403111059)) (node (lf 12416524441) (lf 7822338307344378200092) (lf 12416524441) (lf 12416524441)) (node (lf 1744981) (lf 1157502079175065608) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 7305649318299359805448) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10404368998033204142090) (lf 1144031966183538774) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 466993) (lf 8855364983772758523934) (lf 466993) (lf 466993)) (node (lf 14564384921) (lf 1062938032275816462) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910140) (lf 82472901722126) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 40134926082057) (lf 3359007) (lf 7748542320551616135190) (lf 40134926082057)) (node (lf 1491118) (lf 9297861658262689251352) (lf 1491118) (lf 1491118)) (node (lf 1486230763086635018) (lf 9372062977818008420398) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 106390194915959185433296928) (lf 17248698450) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046286980775231620) (lf 3539277) (lf 9076680879959936892964) (lf 7527046286980775231620)) (node (lf 16174686377) (lf 7895918118056491204636) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728646) (lf 8855401037858544992332) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 111225898279995991998988336) (lf 1157560357721391178) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 30238247673863) (lf 3473791) (lf 891820483057057842) (lf 30238247673863)) (node (lf 1126004373065261210) (lf 9371927859933582409756) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1761367) (lf 1157554855733985288) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 891787497708077064) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120409073868947) (lf 5829873768000938803216) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105521) (lf 9372026945722454507560) (lf 2105521) (lf 2105521)) (node (lf 67626072694859) (lf 891801246972297238) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 108861181181966) (lf 1056893) (lf 1056893)))) (node (node (node (lf 900812294115631236) (lf 3457325) (lf 9076536759274302636058) (lf 900812294115631236)) (node (lf 11879653541) (lf 7527046284777389129752) (lf 11879653541) (lf 11879653541)) (node (lf 8634058124478159274122) (lf 9150566944242804670516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974919) (lf 107762944606258) (lf 974919) (lf 974919))) (node (node (lf 96216999387275) (lf 3211615) (lf 9224317882944665042980) (lf 96216999387275)) (node (lf 134702859460773) (lf 9297933718055750565916) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965201) (lf 9298239990318203011150) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 141303619682414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782161559) (lf 963877533110681628) (lf 1126015363751493682) (lf 118209782161559)) (node (lf 16980091067) (lf 6715425577628246376478) (lf 16980091067) (lf 16980091067)) (node (lf 119311441649815) (lf 10805673996) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140443) (lf 8707809033486695284744) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 846764701413228684) (lf 8043492064049366286352) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 117111478853765) (lf 8855247897879028072492) (lf 117111478853765) (lf 117111478853765)) (node (lf 138003407790235) (lf 882794047985975322) (lf 138003407790235) (lf 138003407790235)) (node (lf 3416479) (lf 9224254820455253835790) (lf 3416479) (lf 3416479)))) (node (node (node (lf 909811796654784651) (lf 3522875) (lf 1107970178647736346) (lf 909811796654784651)) (node (lf 130303739076749) (lf 7896026202248525037592) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 9298140897932261146678) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 945863684692525124) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854093) (lf 3457393) (lf 13154238532) (lf 26939175854093)) (node (lf 16577388695) (lf 7379517370382741323804) (lf 16577388695) (lf 16577388695)) (node (lf 185823505596499) (lf 9372063002007264231514) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982863540) (lf 639585917232857096) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 828750302635278472) (lf 1144021519950659638) (lf 9224434995226674561094) (lf 828750302635278472)) (node (lf 8523341871) (lf 7600896314765679738910) (lf 8523341871) (lf 8523341871)) (node (lf 9076798002144061472918) (lf 1157560353560641548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084829) (lf 9076536751577721241612) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 7010483411371519295630) (lf 7600878292670588829712) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 118211393167559) (lf 8855364991469339918380) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826911) (lf 11006148641) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 8707556839604143472662) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1138821) (lf 3178773) (lf 7231862349700968775702) (lf 1138821)) (node (lf 1318945) (lf 7822320286348798918672) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 9298140892434703007788) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 891802896977936420) (lf 6376054863) (lf 6376054863))) (node (node (lf 42333143932939) (lf 3473729) (lf 9224263834251578359834) (lf 42333143932939)) (node (lf 1062952877965025420) (lf 8043618169236979400728) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724033677) (lf 9372080996614564446262) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639371844329504812) (lf 1157559257807093828) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907429036952849072140) (lf 3277173) (lf 115462009143366) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 7527109337371195686940) (lf 3825639449) (lf 3825639449)) (node (lf 120410819158163) (lf 9372081032898448162936) (lf 120410819158163) (lf 120410819158163)) (node (lf 8523817079) (lf 82472499068936) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 981891933633462330) (lf 9002956974950468698186) (lf 1269787)) (node (lf 17114325179) (lf 9150422816960100646942) (lf 17114325179) (lf 17114325179)) (node (lf 8120901719) (lf 1157509776159227918) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 115458116829196) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764803079) (lf 3195163) (lf 137449020801046) (lf 4764803079)) (node (lf 95119098552453) (lf 9298275985030361579536) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512009) (lf 9150512897748741242926) (lf 13490512009) (lf 13490512009)) (node (lf 17114587295) (lf 13153894433) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 3457353) (lf 135250937036836) (lf 95118293082253)) (node (lf 7583703081) (lf 9372080980121890029592) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330831) (lf 9372026955618059157562) (lf 61029271330831) (lf 61029271330831)) (node (lf 1135039063399170220) (lf 1157560357452955718) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 5704491033) (lf 3375485) (lf 137453047332946) (lf 5704491033)) (node (lf 67624059232283) (lf 9371864809538799108124) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241820741) (lf 9127075848) (lf 6241820741) (lf 6241820741)) (node (lf 1144050661371822294) (lf 9224110701968642834440) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102815008792731) (lf 6346364587667236257808) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 9150566932148176764958) (lf 1564849) (lf 1564849)) (node (lf 14564270233) (lf 1107974028549603342) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 84671925010446) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92918464454789) (lf 3522847) (lf 1062931982814380054) (lf 92918464454789)) (node (lf 1333096279248805896) (lf 7379409281792660979736) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 113813212455051) (lf 7896044232040197341236) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777873) (lf 1056878) (lf 1777873) (lf 1777873))) (node (node (lf 17043571204103) (lf 3227987) (lf 9076689887159191650340) (lf 17043571204103)) (node (lf 168229171789875) (lf 9371657643955939688476) (lf 168229171789875) (lf 168229171789875)) (node (lf 999912930287337614) (lf 9150666036628746534988) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16174948529) (lf 141301337931858) (lf 16174948529) (lf 16174948529))) (node (node (lf 47832447049751) (lf 878294295977984016) (lf 108859033698354) (lf 47832447049751)) (node (lf 4094124077) (lf 8043537107742221467678) (lf 4094124077) (lf 4094124077)) (node (lf 52232641470487) (lf 1107974028146950152) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056315) (lf 1125974681821003784) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 7600761199080276983824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 8855220876281263800364) (lf 1663171) (lf 1663171)) (node (lf 104576584825608357357895706) (lf 1098966829831716886) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 134149948997646) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1812045835) (lf 3162419) (lf 111061009776666) (lf 1812045835)) (node (lf 33538124849165) (lf 6715425574329711493144) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 8043618185729653817398) (lf 59928551710789) (lf 59928551710789)) (node (lf 16644964552) (lf 115459526115378) (lf 16644964552) (lf 16644964552))) (node (node (lf 96217938911371) (lf 3473761) (lf 13556596786) (lf 96217938911371)) (node (lf 134153036538020) (lf 7600842270470639566876) (lf 134153036538020) (lf 134153036538020)) (node (lf 14027432137) (lf 9372062998708729348180) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 1108019659557224564) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 963857191877664914) (lf 927848736225869854) (lf 7748542345840383574084) (lf 963857191877664914)) (node (lf 16980091053) (lf 8043591150937750011934) (lf 16980091053) (lf 16980091053)) (node (lf 135804116164807) (lf 1157532865769537548) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578791643) (lf 9224470989938833129480) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 52228882915351) (lf 6420241635954756255760) (lf 52228882915351) (lf 52228882915351)) (node (lf 954873085387358340) (lf 7527109346167288709164) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1126020317460381850) (lf 909811795781828634) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 9224281842053018107918) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597579) (lf 3293461) (lf 738672809643114518) (lf 1597579)) (node (lf 270353) (lf 9298059812248247402512) (lf 270353) (lf 270353)) (node (lf 48933166964745) (lf 9298276000423524368428) (lf 48933166964745) (lf 48933166964745)) (node (lf 6375989279) (lf 1062939682818326564) (lf 6375989279) (lf 6375989279))) (node (node (lf 42334217805837) (lf 3178821) (lf 1107970178648227866) (lf 42334217805837)) (node (lf 1360147564766560303) (lf 8043681219631762702360) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 936861435992506508) (lf 9298077849736501100602) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057873069) (lf 909835981346619425) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114908697059465) (lf 3375481) (lf 135253218738246) (lf 114908697059465)) (node (lf 8120639513) (lf 8043618171436002656284) (lf 8120639513) (lf 8120639513)) (node (lf 133605092909203) (lf 17247879201) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440148023) (lf 9002686722688942260232) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437539397643) (lf 1135017070347386952) (lf 9076897073632771997770) (lf 32437539397643)) (node (lf 12819226783) (lf 7600977379558972555294) (lf 12819226783) (lf 12819226783)) (node (lf 5973385241) (lf 17248141326) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245805) (lf 135249326424076) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122313) (lf 3326235) (lf 1107967979624480790) (lf 1122313)) (node (lf 94569275629700) (lf 6346382606463792283672) (lf 94569275629700) (lf 94569275629700)) (node (lf 14027399305) (lf 9150566940944269787182) (lf 14027399305) (lf 14027399305)) (node (lf 778273) (lf 13288128545) (lf 778273) (lf 778273))) (node (node (lf 112710479093893) (lf 3244363) (lf 909817289648783396) (lf 112710479093893)) (node (lf 11879702697) (lf 6641539521041959993372) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 8855365009061525962828) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 945866983227408458) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 151738242007064) (lf 3473789) (lf 137454792163436) (lf 151738242007064)) (node (lf 94905178124558541550665754) (lf 9298113862040845713436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470319301) (lf 141296371384328) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050111280234678) (lf 111059801817096) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 102814874558603) (lf 7379382255796850196496) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548465) (lf 9372026940224896368670) (lf 1548465) (lf 1548465)) (node (lf 51133398278171) (lf 738678859641421846) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578693311) (lf 7231862345302922264590) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 110512261111941) (lf 3309861) (lf 90170288537626) (lf 110512261111941)) (node (lf 11342749833) (lf 7895918115857467949080) (lf 11342749833) (lf 11342749833)) (node (lf 129207314800843) (lf 8855355988668131672116) (lf 129207314800843) (lf 129207314800843)) (node (lf 1712289) (lf 16509747233) (lf 1712289) (lf 1712289))) (node (node (lf 43433863553039) (lf 3359063) (lf 9002920925262728740900) (lf 43433863553039)) (node (lf 4094074931) (lf 6641602571436743295004) (lf 4094074931) (lf 4094074931)) (node (lf 7583965263) (lf 9372062994310682837068) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 1157560358258262098) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044238889312262) (lf 878304192119652376) (lf 1062960569982206002) (lf 10256777044238889312262)) (node (lf 8389107765) (lf 8043555122140730982430) (lf 8389107765) (lf 8389107765)) (node (lf 65426780905495) (lf 1157503178955145228) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 9224254817156718952456) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 4093878299) (lf 9371648630159615164432) (lf 4093878299) (lf 4093878299)) (node (lf 1459212463857270853) (lf 6862999537914772619308) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 122610245066907) (lf 1125988427595989014) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 78072707956750) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5033385995) (lf 3326259) (lf 134150754304026) (lf 5033385995)) (node (lf 11068532865974057410572) (lf 7822230218754297856024) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928820162629) (lf 9371864823832450269238) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355549610152) (lf 135250735710258) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 783713206245908618) (lf 3244397) (lf 16375513138) (lf 783713206245908618)) (node (lf 34638307680279) (lf 7379508363183486566428) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027399313) (lf 9372026971011221946454) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576181) (lf 1157562559697469558) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 900827139132686376) (lf 9224281871739832057924) (lf 1253401)) (node (lf 4228341807) (lf 7600878300367170224158) (lf 4228341807) (lf 4228341807)) (node (lf 122609976533143) (lf 945844441829752844) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134010) (lf 7748272099076415275020) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572614550798358) (lf 9297933711458680799248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5302198343) (lf 7600977387255553949740) (lf 5302198343) (lf 5302198343)) (node (lf 6241869853) (lf 1157554856941944858) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 9076861011850404134926) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 11074084997) (lf 3227927) (lf 107762206408726) (lf 11074084997)) (node (lf 1319057) (lf 9371864802941729341456) (lf 1319057) (lf 1319057)) (node (lf 12101460473106039078920) (lf 7822230230848925761582) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14967070927) (lf 1157559255659610148) (lf 14967070927) (lf 14967070927))) (node (node (lf 86321394720907) (lf 3293509) (lf 11006263332) (lf 86321394720907)) (node (lf 104465417232526) (lf 7896134288639582126104) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 945864784204152902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 13556891722) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9371783744745506291740) (lf 16711622839) (lf 16711622839)) (node (lf 8929188018558074372242) (lf 137449759055994) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775538391) (lf 8707556831907562078216) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50031738740763) (lf 963886881576763476) (lf 1108019656671527022) (lf 50031738740763)) (node (lf 516145) (lf 9298077834343338311710) (lf 516145) (lf 516145)) (node (lf 14564384981) (lf 891801246435426318) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606975724) (lf 1098955282677874700) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 22541666230281) (lf 3473693) (lf 9224254824853300346902) (lf 22541666230281)) (node (lf 12215238824) (lf 7379400274593406222360) (lf 12215238824) (lf 12215238824)) (node (lf 50033081294923) (lf 9298239972726016966702) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056857) (lf 17248632906) (lf 1056857) (lf 1056857))) (node (node (lf 7526974222789667537028) (lf 3391821) (lf 7748515306650433257508) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 7526983236581629083676) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 8855392030659290234956) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 141300801060938) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 17044108140551) (lf 3383707) (lf 135256305746036) (lf 17044108140551)) (node (lf 104466222637210) (lf 8855419025868775440412) (lf 104466222637210) (lf 104466222637210)) (node (lf 134154915848402) (lf 909815644542287880) (lf 134154915848402) (lf 134154915848402)) (node (lf 13872528070710259286072) (lf 134149546344456) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 102815008776331) (lf 7895891089861657165840) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515681) (lf 7379508369780556333096) (lf 1515681) (lf 1515681)) (node (lf 52232909905947) (lf 88520752775190) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061708849987774) (lf 9224110705267177717774) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 110512261243017) (lf 3506473) (lf 7748371185964799000602) (lf 110512261243017)) (node (lf 12416524425) (lf 7379454317788934766616) (lf 12416524425) (lf 12416524425)) (node (lf 8043708269824413548682) (lf 8855392017465150701620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16242262210) (lf 16778535034) (lf 16242262210) (lf 16242262210))) (node (node (lf 81605370723237347941498886) (lf 3391835) (lf 945846089083928612) (lf 81605370723237347941498886)) (node (lf 4094074917) (lf 7822194192156302082076) (lf 4094074917) (lf 4094074917)) (node (lf 5436448785) (lf 9298140911126400680014) (lf 5436448785) (lf 5436448785)) (node (lf 1126035163149394130) (lf 1157560360003092588) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 118207768879251) (lf 878288799225069596) (lf 115456103563314) (lf 118207768879251)) (node (lf 12685107381) (lf 8855220868584682405918) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748167) (lf 1157509776025010188) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702429936633724986) (lf 7748542312855034740744) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736280076) (lf 7379409277394614468624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521466949) (lf 7822230229749414133804) (lf 178126521466949) (lf 178126521466949)) (node (lf 138003407855819) (lf 10805788698) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 882783599672721422) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403045515) (lf 3506487) (lf 909811792090644506) (lf 10403045515)) (node (lf 130304007577741) (lf 7379517368183718068248) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 7896161326730020814902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 137454793089226) (lf 1157533969039278148) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 927837191354310794) (lf 3375473) (lf 111063828348996) (lf 927837191354310794)) (node (lf 16577405111) (lf 8855247889082935050268) (lf 16577405111) (lf 16577405111)) (node (lf 1522266157846528083) (lf 9150666044325327929434) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641074869) (lf 9076428662987640897544) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5973155865) (lf 1135014320159031342) (lf 909835983762571334) (lf 5973155865)) (node (lf 4228309023) (lf 9371765731446508404766) (lf 4228309023) (lf 4228309023)) (node (lf 8191327264458147414166) (lf 1098966829160628236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372076526007534436538) (lf 90169349013516) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122606218076311) (lf 9371729694952907980816) (lf 122606218076311) (lf 122606218076311)) (node (lf 47834057990151) (lf 9150503889449974857772) (lf 47834057990151) (lf 47834057990151)) (node (lf 8389369933) (lf 1157560354500165658) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 9076897040647423164430) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 13221798021) (lf 3375385) (lf 129752439291926) (lf 13221798021)) (node (lf 160531650773029) (lf 9298140877041540218896) (lf 160531650773029) (lf 160531650773029)) (node (lf 110514274869385) (lf 9371783754641110941742) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587351) (lf 1157562554194542628) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093899) (lf 3227975) (lf 115459727441956) (lf 112710479093899)) (node (lf 3288703017) (lf 9150666008041444212760) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 8855419042361449857082) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416012) (lf 141300532625478) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14161207443) (lf 3219847) (lf 129756465823826) (lf 14161207443)) (node (lf 16711622825) (lf 7896125283639350624284) (lf 16711622825) (lf 16711622825)) (node (lf 64327135158341) (lf 725157614459142152) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 7453223270889304653832) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10404369013426366930954) (lf 1144046259834699888) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1056817) (lf 9371873817837565493278) (lf 1056817) (lf 1056817)) (node (lf 14564368585) (lf 1157554856136638478) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609204256956) (lf 675618012786769934) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 9740061028098951421958) (lf 3408159) (lf 909809595483504662) (lf 9740061028098951421958)) (node (lf 1384489) (lf 9371648634557661675544) (lf 1384489) (lf 1384489)) (node (lf 1486237360156401674) (lf 9372080992216517935150) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1827033) (lf 15839010924) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980976582788) (lf 3359055) (lf 7453376408669798318116) (lf 7527046286980976582788)) (node (lf 16174686353) (lf 8043492070646436053020) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 9298122895628379537484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 1157562556744679498) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47830433718279) (lf 3506559) (lf 909834881834975282) (lf 47830433718279)) (node (lf 137451571470490) (lf 9372026939125384740892) (lf 137451571470490) (lf 137451571470490)) (node (lf 48934106587207) (lf 88519813742600) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130777) (lf 1062924286098292744) (lf 16712130777) (lf 16712130777))) (node (node (lf 6862900449933387776138) (lf 6420169578360718196752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105505) (lf 9372080988917983051816) (lf 2105505) (lf 2105505)) (node (lf 50033349713947) (lf 1157540563022135318) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056889) (lf 111060204470286) (lf 1056889) (lf 1056889)))) (node (node (node (lf 900812294652502148) (lf 3506477) (lf 9224110711864247484442) (lf 900812294652502148)) (node (lf 12416524453) (lf 7822194189957278826520) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 9298140896832749518900) (lf 1679437) (lf 1679437)) (node (lf 16712081609) (lf 141300398063666) (lf 16712081609) (lf 16712081609))) (node (node (lf 113809185431691) (lf 3318163) (lf 9003074047650059616292) (lf 113809185431691)) (node (lf 103366442524836) (lf 9371720694350722990108) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448525) (lf 9372026966613175435342) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 135250735710318) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985488019) (lf 981891931620196380) (lf 1126029657402867762) (lf 100615985488019)) (node (lf 12685058221) (lf 6862999530218191224862) (lf 12685058221) (lf 12685058221)) (node (lf 135804250415255) (lf 17248124940) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229403) (lf 9076743914961557405704) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 103364831715468) (lf 8855148803294062952464) (lf 103364831715468) (lf 103364831715468)) (node (lf 117111747289221) (lf 9150395803058917769260) (lf 117111747289221) (lf 117111747289221)) (node (lf 1126021967331868874) (lf 882790198017556506) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3449251) (lf 9002902898769591320590) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 3350935) (lf 1125984577425653786) (lf 1155085)) (node (lf 130304812884109) (lf 9297978751853001097240) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 9150666024534118629430) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 1157540566109143108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898509) (lf 3482023) (lf 134153572876356) (lf 44531361898509)) (node (lf 1107989974287310998) (lf 7896026204447548293148) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 120410953392339) (lf 9372081016405773746266) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004367540) (lf 7231763262812585050120) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 972865490711134344) (lf 900827140340645946) (lf 1098987168515080262) (lf 972865490711134344)) (node (lf 8523341855) (lf 7822257243650597011486) (lf 8523341855) (lf 8523341855)) (node (lf 9076798001593970114710) (lf 1125988426924900364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727731888189) (lf 9395650572) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8191075032088930599054) (lf 7896026197850478526480) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 963883583378350274) (lf 9371873825534146887724) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087639) (lf 11007172644) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 693636813369327638) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1204357) (lf 3195157) (lf 7453223278585886048278) (lf 1204357)) (node (lf 270367) (lf 7896107262643771342864) (lf 270367) (lf 270367)) (node (lf 44535120453701) (lf 9371927868729675431980) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523604055) (lf 909817295487451172) (lf 8523604055) (lf 8523604055))) (node (node (lf 24740957921293) (lf 3506497) (lf 9002920919765170602010) (lf 24740957921293)) (node (lf 1062952877763625100) (lf 9371783742546483036184) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 8043681238323460374586) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399271468) (lf 1157560357318737988) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82209907429036952849072136) (lf 3309941) (lf 129755660517446) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 7600896313666168111132) (lf 8120639541) (lf 8120639541)) (node (lf 133604958691475) (lf 88519813898248) (lf 133604958691475) (lf 133604958691475)) (node (lf 69827109511255) (lf 675614714251886600) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 17044376608779) (lf 1135014320964337722) (lf 9076743951245441122378) (lf 17044376608779)) (node (lf 12819292335) (lf 9297996769550045495326) (lf 12819292335) (lf 12819292335)) (node (lf 5973401625) (lf 738678859104550926) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 129751768203276) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1543626759) (lf 3244315) (lf 891795194289471510) (lf 1543626759)) (node (lf 99517145063557) (lf 9372062961325334003728) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399365) (lf 9298086850338686091310) (lf 14027399365) (lf 14027399365)) (node (lf 778333) (lf 13154656324) (lf 778333) (lf 778333))) (node (node (lf 112710479126669) (lf 3490121) (lf 137449960325156) (lf 112710479126669)) (node (lf 7583703057) (lf 6198817663272125448220) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465414) (lf 9372080998813587701818) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 1126008769299300422) (lf 8523751535) (lf 8523751535))) (node (node (lf 5704687641) (lf 3391869) (lf 15838593132) (lf 5704687641)) (node (lf 67624193450035) (lf 8043708243428550230044) (lf 67624193450035) (lf 67624193450035)) (node (lf 7852433477) (lf 10805641224) (lf 7852433477) (lf 7852433477)) (node (lf 1144050661371822262) (lf 9127215112) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407194837147) (lf 6420151563962208682000) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564833) (lf 9298140884738121613342) (lf 1564833) (lf 1564833)) (node (lf 16711884953) (lf 1125988427059118094) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186097745982) (lf 9002704740385986658318) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110510650499205) (lf 3178789) (lf 9076861016248450646038) (lf 110510650499205)) (node (lf 10920724719606218129416) (lf 7526983234382605828120) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129207314784459) (lf 8043618184630142189620) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105561) (lf 2105454) (lf 2105561) (lf 2105561))) (node (node (lf 43431850270727) (lf 3277139) (lf 9224263839749136498724) (lf 43431850270727)) (node (lf 168229171806259) (lf 6862945485923151052828) (lf 168229171806259) (lf 168229171806259)) (node (lf 1712209) (lf 9298239989218691383372) (lf 1712209) (lf 1712209)) (node (lf 1153054011597390000) (lf 1098993768604794962) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47832446984199) (lf 954870333050617872) (lf 1098987168514752562) (lf 47832446984199)) (node (lf 4094124061) (lf 6641602572536254922782) (lf 4094124061) (lf 4094124061)) (node (lf 65426781003847) (lf 1125988426656464904) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979483) (lf 7453367386077380771848) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539877081226) (lf 7822122127965194256400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1728707) (lf 9297942734051098345516) (lf 1728707) (lf 1728707)) (node (lf 104576584816600607743361050) (lf 1157559254720086038) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105585) (lf 135249460641806) (lf 2105585) (lf 2105585)))) (node (node (node (lf 5033271307) (lf 3195187) (lf 115459056353306) (lf 5033271307)) (node (lf 59927477723173) (lf 6862999526919656341528) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 9371846809433940754486) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644964520) (lf 141303082745906) (lf 16644964520) (lf 16644964520))) (node (node (lf 113810124955787) (lf 3490145) (lf 14093533234) (lf 113810124955787)) (node (lf 1098981675520925860) (lf 8043564128240474112028) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 9372081013107238862932) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028083) (lf 1157560360539963508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870386017198226) (lf 963877533244899358) (lf 909834884250943556) (lf 963870386017198226)) (node (lf 16980091037) (lf 6863008537417445982238) (lf 16980091037) (lf 16980091037)) (node (lf 118211661586583) (lf 891801246301208588) (lf 118211661586583) (lf 118211661586583)) (node (lf 138005018534075) (lf 6051171644292049518604) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696870927) (lf 6641602564839673528336) (lf 34636696870927) (lf 34636696870927)) (node (lf 954875284410613892) (lf 7600896322462261133356) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6241869909) (lf 1157536165243994138) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 8707809036785230168078) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597587) (lf 3326229) (lf 9076536757075279380502) (lf 1597587)) (node (lf 1319071) (lf 9371846788543219826704) (lf 1319071) (lf 1319071)) (node (lf 12101460473106039095364) (lf 9372062976718496792620) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8523603999) (lf 1157554857613033508) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887797112474236461066) (lf 3195205) (lf 1125984577426145306) (lf 9887797112474236461066)) (node (lf 1360147564766552078) (lf 7822338305145354944536) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 1062963875027697804) (lf 9371864826031473524794) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127639757) (lf 909835987185123398) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697043081) (lf 3408249) (lf 137452242026566) (lf 114908697043081)) (node (lf 12416639157) (lf 8855274910680699322396) (lf 12416639157) (lf 12416639157)) (node (lf 133605361344659) (lf 134151224172660) (lf 133605361344659) (lf 133605361344659)) (node (lf 69826975031351) (lf 9076473698983914684424) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738724379) (lf 963882483530252364) (lf 9003074072938827055186) (lf 50031738724379)) (node (lf 17114325167) (lf 7822338308443889827870) (lf 17114325167) (lf 17114325167)) (node (lf 8120901705) (lf 88520215904270) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 137448349712396) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13745036271623) (lf 3375389) (lf 1125982378402398230) (lf 13745036271623)) (node (lf 98967322140804) (lf 6641530511643681980440) (lf 98967322140804) (lf 98967322140804)) (node (lf 14564270217) (lf 9298140893534214635566) (lf 14564270217) (lf 14564270217)) (node (lf 761945) (lf 13288874054) (lf 761945) (lf 761945))) (node (node (lf 112711552835717) (lf 3260747) (lf 945846087204618276) (lf 112711552835717)) (node (lf 11879702673) (lf 6715326497336932417564) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 9298086866831360507980) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 1157540566511796298) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 151738242203672) (lf 3506557) (lf 16375513198) (lf 151738242203672)) (node (lf 11585104751533025091610) (lf 9371900838335818137628) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134704738771141) (lf 882794046778015752) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 115457848393736) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603019) (lf 7526956208386795044880) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548449) (lf 9298275992726942973982) (lf 1548449) (lf 1548449)) (node (lf 67626206978075) (lf 10066599958) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061709118619870) (lf 7453223274187839537166) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 92919001391241) (lf 3326245) (lf 738675004639838234) (lf 92919001391241)) (node (lf 1384613) (lf 8043492068447412797464) (lf 1384613) (lf 1384613)) (node (lf 120410416439435) (lf 9298077846437966217268) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153043564894748832) (lf 16510099574) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 43432789794827) (lf 3424599) (lf 9076707901557701165092) (lf 43432789794827)) (node (lf 3557187621) (lf 6862963500321660567580) (lf 3557187621) (lf 3557187621)) (node (lf 5436465169) (lf 9372081008709192351820) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 1157562557281550418) (lf 16846348531) (lf 16846348531))) (node (node (lf 10256777044239291965446) (lf 900827138058944536) (lf 111058056986674) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 9371720695450234617886) (lf 4094009373) (lf 4094009373)) (node (lf 103367511432038939215151174) (lf 725162012774154252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1702429936701104218) (lf 8707754990291166740488) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 6241361947) (lf 6346391609265000529936) (lf 6241361947) (lf 6241361947)) (node (lf 1459212463857270853) (lf 7379508371979579588652) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356811) (lf 1157562553255018518) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227907) (lf 1098956382189010958) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597722763) (lf 3359031) (lf 135250265948186) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 7896017195049270280216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 7896134305132256542774) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 141303753916466) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764490) (lf 3309933) (lf 16509747250) (lf 927828394321764490)) (node (lf 65424633258007) (lf 7527082315773431414812) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948497) (lf 9298276023513268551766) (lf 16174948497) (lf 16174948497)) (node (lf 134706483601589) (lf 76974940848136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1677910025) (lf 1135014319756378152) (lf 945863681269973060) (lf 1677910025)) (node (lf 4228341791) (lf 7896026205547059920926) (lf 4228341791) (lf 4228341791)) (node (lf 135804653068439) (lf 1157540562351046668) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372081034555501002938) (lf 9002650696090946486284) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 86441664369572614550798350) (lf 9371720687753653223440) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5839069255) (lf 7822338316140471222316) (lf 5839069255) (lf 5839069255)) (node (lf 6241820749) (lf 141297579835418) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 1098956382189502478) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 13221568645) (lf 3277079) (lf 108861718052886) (lf 13221568645)) (node (lf 1351717) (lf 9150512881256066826256) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 9150395804158429397038) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587355) (lf 1107975679092113444) (lf 17114587355) (lf 17114587355))) (node (node (lf 95117487743115) (lf 3342661) (lf 107763145932836) (lf 95117487743115)) (node (lf 3288719401) (lf 8043735262827291246616) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 9371873833230728282170) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104396091565) (lf 1157540566243360838) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252850312) (lf 3506553) (lf 134153975529546) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 8043681221830785957916) (lf 12416622761) (lf 12416622761)) (node (lf 8929206032956583854226) (lf 725156514947497992) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775538359) (lf 90169080578056) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50031738707979) (lf 1135023667417153620) (lf 1126034055449444462) (lf 50031738707979)) (node (lf 499769) (lf 7896134291938117009438) (lf 499769) (lf 499769)) (node (lf 14564384969) (lf 909815644944941070) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 1107962482066833420) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 40133852274697) (lf 3490077) (lf 7453376400973216923670) (lf 40133852274697)) (node (lf 1425576) (lf 7526974227183351070744) (lf 1425576) (lf 1425576)) (node (lf 50032947060747) (lf 9372026949020989390894) (lf 50032947060747) (lf 50032947060747)) (node (lf 729121) (lf 14093533217) (lf 729121) (lf 729121))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 882795694300626980) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 7600770212876601507868) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 9150539935839179931724) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 1098989370558283850) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 3408255) (lf 137455329034356) (lf 30238650343447)) (node (lf 137451705696443) (lf 9150566931048665137180) (lf 137451705696443) (lf 137451705696443)) (node (lf 134154714497220) (lf 945844441561317384) (lf 134154714497220) (lf 134154714497220)) (node (lf 13872528070710125068344) (lf 135249057988616) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120407194820747) (lf 8043465042451602014224) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105529) (lf 9371765736944066543656) (lf 2105529) (lf 2105529)) (node (lf 52232909840411) (lf 141297310908438) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105473) (lf 9529868302) (lf 2105473) (lf 2105473)))) (node (node (node (lf 756688309946753156) (lf 3522857) (lf 8707601877799440515098) (lf 756688309946753156)) (node (lf 1515689) (lf 6641602569237720039448) (lf 1515689) (lf 1515689)) (node (lf 8634004080183119200394) (lf 9298113875234985246772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974959) (lf 16778272890) (lf 974959) (lf 974959))) (node (node (lf 81605370723245044590043142) (lf 3490139) (lf 9002956954059747770404) (lf 81605370723245044590043142)) (node (lf 7852171301) (lf 8043555121041219354652) (lf 7852171301) (lf 7852171301)) (node (lf 7583965257) (lf 9371927887421373104206) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 1126029660020228204) (lf 2007157) (lf 2007157))) (node (node (lf 100615985504407) (lf 878304192388087836) (lf 1098993765584617522) (lf 100615985504407)) (node (lf 12685107373) (lf 9150368773764572102686) (lf 12685107373) (lf 12685107373)) (node (lf 135804250415315) (lf 738678858970333196) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140467) (lf 909801898902110216) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 103914386186381) (lf 7526983229984559317008) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747322053) (lf 7896017206044386557996) (lf 117111747322053) (lf 117111747322053)) (node (lf 120410684874907) (lf 17248239642) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 9002893891570336563214) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624270987) (lf 3522871) (lf 1062934181702942746) (lf 13624270987)) (node (lf 103915460010125) (lf 7527091320773662916632) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 9371900852629469298742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 909834887673495620) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3408241) (lf 115461874925636) (lf 1187857)) (node (lf 12819292311) (lf 9371756723147742019612) (lf 12819292311) (lf 12819292311)) (node (lf 185823237144659) (lf 9298239996915272777818) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664330421) (lf 6051171642093026263048) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210760) (lf 963877534855512118) (lf 9002920943954426413126) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 7379535385880762466334) (lf 8523341879) (lf 8523341879)) (node (lf 9076798002144061571222) (lf 1157559254048997388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 738667308058443788) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 7379508356586416799760) (lf 105014032031887) (lf 105014032031887)) (node (lf 5839052807) (lf 9298077842039919706156) (lf 5839052807) (lf 5839052807)) (node (lf 6241755165) (lf 1125988427864424474) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 6051225692985136201750) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 882795696314450053) (lf 3408153) (lf 10067230742) (lf 882795696314450053)) (node (lf 160532187643941) (lf 9371927853336512643088) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027399367) (lf 8855355985369596788782) (lf 14027399367) (lf 14027399367)) (node (lf 14967038111) (lf 409633) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835723) (lf 3260743) (lf 129753378816036) (lf 112711552835723)) (node (lf 3288702993) (lf 9372026936926361485336) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534031) (lf 9150566947541339553850) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135039063399415980) (lf 1098987171535028294) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161240211) (lf 3244411) (lf 14093762642) (lf 14161240211)) (node (lf 16711622809) (lf 8043699236229295472668) (lf 16711622809) (lf 16711622809)) (node (lf 5704933445) (lf 725162012505718792) (lf 5704933445) (lf 5704933445)) (node (lf 140204310421719) (lf 8707601867903835865096) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10404369013426501148682) (lf 1144052856904466556) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 96718788214909369626001440) (lf 8043735266125826129950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711885013) (lf 88520216395790) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 7231799294908138962958) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205143287027277830) (lf 3440927) (lf 9076707893861119770646) (lf 9740205143287027277830)) (node (lf 26940786647049) (lf 6420178589958019465240) (lf 26940786647049) (lf 26940786647049)) (node (lf 1486237360290619402) (lf 7896026217641687826484) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1827025) (lf 17248911468) (lf 1827025) (lf 1827025))) (node (node (lf 1171471) (lf 3457359) (lf 8707755005684329529380) (lf 1171471)) (node (lf 32439284441139) (lf 8855148809891132719132) (lf 32439284441139) (lf 32439284441139)) (node (lf 936862535504150670) (lf 8855419052257054507084) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577380161132188794928) (lf 1062964971585765458) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47832447000599) (lf 3539327) (lf 945863679390810162) (lf 47832447000599)) (node (lf 137451705688218) (lf 9372062967922403770396) (lf 137451705688218) (lf 137451705688218)) (node (lf 65426915254355) (lf 141296371875848) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712114393) (lf 74774173073416) (lf 16712114393) (lf 16712114393))) (node (node (lf 8043492070650799079562) (lf 6641530507245635469328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445588753034933305504) (lf 6641611587432091074604) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 67626072694811) (lf 1062938032812687382) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 115458251046926) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900812294652559497) (lf 3359023) (lf 10335174682) (lf 900812294652559497)) (node (lf 11342749833) (lf 9371720692151699734552) (lf 11342749833) (lf 11342749833)) (node (lf 44535388921925) (lf 9371927873127721943092) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081577) (lf 108862456250418) (lf 16712081577) (lf 16712081577))) (node (node (lf 96217938927759) (lf 3375457) (lf 9076861023945032040484) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 6862972507520915324956) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448521) (lf 9372062995410194464846) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 141303753916526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 1135014318951071772) (lf 135247849963570) (lf 118208171532435)) (node (lf 12685058205) (lf 7379508364282998194206) (lf 12685058205) (lf 12685058205)) (node (lf 122609976631495) (lf 88520081686540) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067163867) (lf 9003074032256896827400) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1302559) (lf 9150296708473952649232) (lf 1302559) (lf 1302559)) (node (lf 954875284611965122) (lf 9297969755648862617644) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 999919527894007962) (lf 891801247240732698) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3482023) (lf 7748542316153569624078) (lf 3482023) (lf 3482023)))) (node (node (node (lf 15944059559947) (lf 3375425) (lf 7453367395972985421850) (lf 15944059559947)) (node (lf 846773498580074636) (lf 9371765728147973521432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871749) (lf 9372026953419035902006) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1157554859760517188) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 3506545) (lf 135253084520516) (lf 26939175854089)) (node (lf 3825655849) (lf 8043600157037493141532) (lf 3825655849) (lf 3825655849)) (node (lf 133605092925651) (lf 9298276037806919712880) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513849524) (lf 639585921259388936) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878685320454294) (lf 918841538850160698) (lf 9076897071433748742214) (lf 972878685320454294)) (node (lf 12819325111) (lf 7896044219945569435678) (lf 12819325111) (lf 12819325111)) (node (lf 1777753) (lf 1157562552583929868) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 107761535320076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627843104918) (lf 9371765723749927010320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113263121064130) (lf 9371900847131911159852) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087631) (lf 17248321572) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 9224065673668950442006) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p39178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eda95ac30b061a2edc02a8a7ea56709bc69d842508561f043e38c7f255a31cc47c87dd12221f1464187b70c8e4ac639b92af8dae14e2639c26f0f821f1c63f87b70c96190435f84d3099a136c6368c7313fe124c08584c2a55b0a941538bb700a627fa955c647077a0edc0c152a984de1f043e38c7f0f8632141eb8c6d0cf210ac69d529d830a09bc3e087c519061f1c63f87c3190a1edc3258647077a0ec429c81d90dae2c0439b929b0396244433d86790fba2f8c63687fd092602a44ff8c67854e216e26d810884df09bc3e087c519061f1c3e186470d3a216c94e858b0b1e31dc63392a787ae14ca952c5c11d5d4a8e15384db0d7d4a7e1a6878aa53b216c3e387c304de1a7434f87c1077a0ec494e929f25432c0405881dca53f19dc3e087c519061f1c63f87c3190a1edc32383bd076e17e41a9878b2536249c1cd830b061a1f6c5db8a7f11ee060c35f805509ae319a94ec7c10f8a320c3e18c850c8e1b5c36c853518ed4a6e1a985f90e6e1e2c94cc90f252b24a449352878c960ef41dd80a90231216e42d92858f8a1f1c33351c1909a225646e889490b71f1c3e1826f0d3e1f043e28c83190a25ec1db885924424a4c62048598d9a1952137c3b104de0edc3e286510f864704942404d809a0042137c7c10f8a320c3e18c85252a09bc36b86d9250e31dc33887c70f8a1f0c32586670cca088c92486a484df4a6410b86770f821f1c63f87c3190a1edc03e827b17c60a841a8826f10b2216c3ed87df11ee24b43c586310d7d4a6694a86710ca219dc3e087c50f8e31fc3e18c850f6e192c1de83b103ba2c042fc83530f16249c3ed88f7252e1be494792490d4a31b411184d3176e0a9435f529787620edc17052958ca21f043e28c830f86321462086fb25271b6c72552918446199a947c7c5251b1f1c332528b831e4a263a58df8a50f01f433b87c10f8a320c3e38c7f0f8632143db8647250a085c13d8be30d4a0a841a8826f0912216c29c87df18ee24b436c85f10f154a163e087c519061f0c64283b707620b9c62092838db639ae7358e14a50347f4487527f877a0ec40ee4e6b859e39aa93ec06b087549ee03a81c6a4f313ec463c003118e23cc3e8527783e606fa3f3c91b0fcd49d62b38402a4e7047c938c075002149be16b8220a4db16ec27c526b8f82188432741b5870606d41004adba4d60d241a28adaa4d72b3c1a88b12a4d31ef42c285fd0c75493e272924ea4cf0ea43208200a4cb08440ec5263835a06a400852578c76495c471525d8c7649743d252618d56497e31d91ff24bb24cc46f525b842206ac0ec5259873e220c92bc7dd12221cd292ac21106b20dfc1df5253a48a177a51fc0cd019628fa928c2ab0509493e1eb8430a49b01c400841c38b3a14d20e0c1c30016070291fc3c109be185491f864f088216741f34d659ac235941df524b8d9e0bf2924c3d70919298e52480c914c5491e440839ea47f137c91f864ea48b144c28a86d30bc5490e1e083e4a4831b24393523f883212f291ec071016548ee3678724a473161491952378fc623aa91ac7dd122148ce31d883112522382918c92910b1239e3f088e70c7521762fa867f04de11dc42e88b991d222e2917c39f23fe21fc499c9351265204e48e8812a1b7436c2de90d0a45b2314413c90b104d48ae19590e0a45319bc3514d5985660d741118d579ab2355c1df522785660d74111827e9c37386c70e83bea44b084c9078647077d488e3678654a443088c1ae82dea43f0d7415983be82f7084c0bd41fb841e07ea90ec66f0ca9486e41b839f24331f8444352179c4638841df521586fe0cd2909c4430ca948461e18010915b13ec45688128303084c2d28180a41f084c0c0520d87820042905c43d2413213c462520791ba2482902c90b0fed480e21a847087fb0f0c1fe520188ba10f23d4c7b90c161ea28ffc7b90f5147f64948830a3f70e7c47d88fd11091a0e3dd87bf0d0547e6462891f9216247a466c935119947de49a88bc88070f0c20148c989f21f5646486e50faa241a40bc8f3102d47d632083bd075206cc2f0811d03fd47ce3e387c30f8230f461b8679184147c63258011002e47be0098492a3db0eec1d8801d00360a228f5c64b077a0eec0548114a3d346ec21f47cf8f9e000a8e5d1b9104d209603791ca8fa7000c3ea87d28feb07840cf80d9104a24743fa51e7802e0042456c91d1185213e48588ac8fb31f6442751d38f8e1f0c8e951e5878a006c24083e6a3c746bc46051a5800646941104805923620128f0c065039606728efc6db0db2477616291dba39e13e28ecc8dd1191475e47988c6a3ab106c33251d388fe1a728e8c4fb058e473e46488dd10d53b9e773851d1d0d473676f849b1d49472e00d8010a393072c09851c78c8e007429c51c590ca211e48d8846a3871f143e183b70762470616e86faa37f0b4416247ed92361fb2434c8f310d146f621e91bb800622b48dcc90b0f9d46de03780f0a3531c3466f4bc78f8e1f0c8d48bc6a36346c41e851b591ba22c28d9c465087946c645591af923622328d6c7c50f82159439251ab87ae122a8d4c7c70f8619f433f8c34978f2f1c33c8bc4a34f087c00191a5908e246c3e451a380da09a423581cb012546860378010a33f0ec41d483349137247444d46538ca619448cec5670a31466e33e867f19ed) (ReplayFast.packedGroup 6 0xdd46fa8ecd1cde062c0c491df0e6621de48c82f10fc621da666d2e125ba04cc03e87c70f8226741de83b107520044037807100e633349338b3d175a4b94975826f02b633b430492e90f861f043e38d0306a617e410487b707620ea40ea882f106e1f943f0883b125e07b43c3836f25df1d14976c33b19494bae3e187c10f8e340c1a985f904121edc320837525d6075441788370fca1f8441d892f03da1e1c30187450bc633e2975c7c10f8e0ec41d492e983120cd465252e7926a21ba972c7c10f8e1f0c68187c51a020edc1d892e38dae1b6c1708c60a5c3191c1de83b70026060a96fc3bd07624b7408d81d8999b0ef41d88ccca5bb0ef41db864702fd4b6e104818b0c0648ce91981d4a5b31f1c3e0864b077a0eec1d8848d089201dc03c844519f204540ed926719ba288c59e8bad0196062c6c252d791d2208a96acd4308123a12969c07700214b460ad920ea53f1b6c94f52cfa59a237a3ffc63b1042244c47147df8fbe1ffa966c935107506de0db8010a5971f143e187c10d921c9439386fb0a760ba416492c989ee4b1e8e782c2a5731f143e092b8a58b370473383b707520bf476a82ef04dd4b0e2608402a58301c493352b98ae21c92628c7c70f861f0462892b91a054afe74384651d754af6551870d15354aee3e287c30f8234143868cf2a57319f46084c518f8e1f046284cc9861a4a6a628c6790cfe302a5fcc7c70f8a192c32384310cc928566588a150f821f1c66487c3199e314433d8c4117f1314650a8e671962383c3e08c51256f0edc1d882dca56b10ac1f152af87aa4ab68e0821ea5571f8c40152a9877632c43e08a150f86333c3e38cc907620a245fc92a18cf638fa628c2cf18a14a4e3e287c30c8e1bec38086cd0a653a6632583bd077602f405d806f022d333603881d89987192c1de83bb00a60462658c7c70f8a093c3334c8fa44e199a50acc8f142a1f0c3e386a50f8a4a4463c4c8f8f861f043e28ccd199e3144592929298f31f0c3e38c790d4930861e891c104392c963e387c50f861bec328869c942b1f143e08ccd0f86333c50a86db1d32314250ac7c30f8e1a9403e86770f8233243db864b0c820eec1d4869d0cde19c46478b25014a285410682a709b61afc47f87e11002041405f8295098230840668cb0991f1f043e18ccf0f6e19041d883a9041217e41a9878b125e1f8441b81d5030a0cec2f18c8f031e330a94ec7df11f547c604b80109d331f0c1db87c70d4a09ec1d88c838dae0b9a63fc593253531e61dd83b104fd31b61dd83b118da08a463bc013051131b61dd83b100223104111805b012e0a12620c3bb07620a025f1c7c70f8a199c02a8664976f1f143e0872695ef047c00848a591fa22924bdc127024a2bda42dc01900211f763ee841490af085c17347dd879214e2150c7e310ad09be3e387c50cca09bc3e087c519061f1c63f87c3190a25ec3ee8c6d0cf20a8463b86d91da611dc73f86f90d9a147c76044778f8a1f0c1db83b10e020f9c00e82dc854331e41e487c10f8e31fc3ee8c6d09a61f0c64286790bea1f1464187b7076e0ec442d807d08ee22d445b87db0fbe23dc49686bf07320a84152878b17c62edc36b86db188227fe11182e690b71f043ee8c6d10b600b432583bd077604648f889fe98f3216c01686470c9610c43e087c718fe1f0c64287dd18da19e413783bd076e060c2998a7f02de370408e856702cd2dd608d80108fbb1f741378b751da6117494e840504de1f043e287c30c8e190438086f905921b243668ed51d82399c16188650f9622341e88e7f08363a642b9854718f14a7613787dd16ea3b4c42d802d0f8225ec3258647077a0edc1eb924f0916060c2998a7f0d9a05bc32a8dc1088649d25bac7c10f8a320c3e18c850c8e1b5c36c8c7707ae14e2580c07300211f7642d802d04de1f043e38c7f0f86321432586470cf64ad45f1928713fe4a74249807d01622c045ba8c7725424abc3ee52a190b600b43e087c51906191c1de83b70b264ada3eec7c30f8232141a985f90f8e31fc26d82a7041a1f1464187b7077a1f725bac7c30f8232141a985f90f8e31fc26d82a7041a1f1464187b7077a1b642c587dd8e6e243c48887db0fba20c43fe88e303aa041431d818503d202fc9338b74a53b1f043e38c7f0f86321433d8be310b600b432383bd076e0ec41eb8c77030629fc09292a0a3e31f043e38c7f0f86321433c826f1ae2022493f8b0098e701e4008485b84de1f043e28c830f8e31fc3e18c8512f6192c3238c730cf619e45f18c6d256a4ab4954848b092601cc03e80a9016227fc580820d054e17e41a9885b0ff61f6c41881d5253a14cc2c2859318f229fc28091f125554ad63e087c51906191c1de83b7061a4ad495bc18314fd4ab63e087c5190631dc2c587c3190a1b643e38c7f18e619e4636867b17c609bc3db83bb07621cdc48887dd0ffa4ab49438d4313fe0a9c380885b25674a4414452ad8f821f146418c770b161f0c64286d90f6e1cdc48887dd0ffa1f1c63f8c730cf231b433d8be304de192c956885b0856124a42dc07d015227fc106885a98e709bc3e087c519061f1c63f87c3190a1edc69d842508564ab463988f90fba244495a92b318ee1b642c58736a5671f043e28c8304de34ec95a842508561f1c63f92ad18e623e43ee88512566164c53f8055048a)) (q (ReplayFast.packedGroup 6 0x1d143a592ec90bb039409987c10f8e191c1de83b725321f043e383a90c82039409983bd03fe2eb43e18647027204dc676826f10ba049467184fd0bc215dc33987210ed921763e087c710ba49a40928ce2a5bb4b640928a9ea5b3039409992dca56349a494cc17f153d49a63e087c7075219040728133077a07fc5d6899d0c8e04e409b8ced04de13f42bb87210ca933361a985f90f0e320e94c8732977713f42994b758f8e1f0400b83dd01fe338a440c3b1077609fc3e387c325ed21761d883a90ce60cea072c7c30f821f1c68183530bf21f1468087b7076e0ec407287db124e32c442e8677253e1e2c6418c6090bb057c6ae885d0f821f1c0af83b1077632c41448c0b04d237fa42ec7c10f8e32c407287db124e1f0c68183530bf21f1468087b7253e1e2c63086d725e513fe36b82e0836f19dc32583bb076201e4142848f18a228520dac07516e903fe3e387c10c8e0ef41db812503062a7a072c7c30f821f1c68183530412057c3e28d010f6e192c32383bd0776207c48780ff18c2039454f8593061a05dc01681250232338c5118035006e2eec65481b5042e088c605808725620a7c1e483d7142a135442e41b58f6e0edc1d881b481cb191c1de83b702fe057c3e087c50f8e192c1de83bb01ca288c08c804f00a219b2072c7c10f8a1f1c6808ccd19da03fc63092e501ca0c2c0db8bba81cb1f043e380ff18c23334676888104121f0c3e087c71a060d4c3db890f0f8a34042c292e5073e238432383bd076e0ec40c181b701ca00540dac2e70dae1cda072c3bd076e191c0c180f70f821f143e38d010b0a26743db83b100b6039400884ff05c21b5c39940e58f821f143e38d010b0a1f0c68185f90412057c3db864b0c8203945d6860906f218ec61b84d5099e4aa466e92d901d2111420e84bc81cb1f1c3e08641077a055c137836b06e6329461b80e5036906de1de83b70c8e060c01687c10f8a1f1c680858511c21fec3e18d030bf208244ce87b700aa012465484d90c7649a4083860919f202fc5d68151036e499a666c7c10f8e22043e18d0306a608243e28d010f6e05640ad8bad04de0c0c1ba839f0f821f1c07f8c610f8a191c1de83b7030633349728a23009e19b2972c15f0f8e1f04151829f1776489c6054ccd8f8e1f04028805514460a8c5dd40ff910220f43e187c10f8e340c1a9820902be1f1468087b70c960ef41dd830702462a7c66686290b0a163c6768ca925ba05640ad8bad04de0dd41cf81f1017e045451180ff0f8e1f0432383b7072a0a8c07d8bbb03e201545d68159241d03fe3e087c70f8a3404666858f19521614676862902462a7c1838881107a1f0c68183530412057c3db8d5102b2056c5d6826f06ea0e7c0f882a301fe2eec02a8d1a999b1f043e387c51a020c1c3e18d030db6243c4bdc7b70e6d13fe3e087c50f8e34040aa815319da1c34137415f8f821f1c6668a9f25aa318497284ff12f61f043e3815f175a333454f820b133a0ef41d881d9030a01c493192eb0022329449281ab06de1f9467c883b0c0607b2975c7c30f821f1c68187c51a024b5463086db069a25ec4ce87b700e2498c0088ca5035633e42f5874b0f0d13fe3e187c10f8e1f1496a8c6112f6057c5d68ccd153e26741db83a9026604e409b8ced04de0bf43908123167a4bac0388011023e1bec27f52eb877a0ec40ec528983164a22429c8fd10a54ba62b282fca5ab0edc1d88cb105b949063e287c124814b063e287c30a5a1b3437c515d82364932410c913104125ee3e087c7199a2a7c1db83b10032006c4bd8bf985ba4a4a4bdc7c10f8e191c1db83b125e1057e73787c70f821f0c681899d0f8a34041db83b10752057c4bd82fd02ba004400c801b05ba318436d92931cd525ee0af8e6f0f821f1c6668a9f133a19041de83b707620ea417d820312f60044412801900260b748ae86d1235a2fe2940d2d51d4145763e287c30c8e13fc299870092f71f043e383a90c820ef40af82fb03fe061438187c51a02333454f830d0b26082c03e87c31a061edc70c811f167a13fc2fc83530dae0754940873282bf1f043e38ccd153e1f140af87270d921b4427fc7c10f8e191c1db83b105c214d4975415f84de39bc3e087c7199a2a7c4ce83bd076e0ec40af801100320b7463084ff25d121be441839e89ff1f1c3e087c51a0239bc4ce815f002225ec3868ced07620edc00c82dd18c2006c6668a9f0f86340c3238123024e2cf467180ab015a06940d3853309fe28543528ca519f21dbc628874b057e45720afc7c10f8a1f1c68086470c820ef41d4886f0e1a33b40af8577023e07fa737c3bd00de4b02437c7c10f8e333454f86470c8221bc08d811f1b9615dc97a486f8c820ef41d4886f03fd38661de83b1034207624bdce6f0f8e1f041db83b100320b7470c82cf18c121be09987c10f8a1f1c6808ccd153e0c342c987c31a061edc1de83b1075225ec0ec86d7167a1ccc2fc8353121a243c3f287db10de249c178878706d64bba97bca150d4a314471f497b8f821f1c32383bd076e0ec408e811b05c214d40ec897b19c54bd609f8ceca5e70edc1d882e6a5e314e417392eb99c6049c63052e983b24b960918b3ca5bf208448987fc999b4b7466681330f8e1f043e18d030f8a34043db815125be05540a9811d02362eb459e8ced04de1cac2c2870d0606) (q (ReplayFast.packedGroup 6 0x2b7219dc33b0f861f04365876e86770ec41de81db0f82192c1dd83a906760dcc65187e5022a499c5018b890316361406482950f951f963e0837319460ec41de81db067606dc3238641076e0ea43f28df9139a379c2dd8deb089605fc0ff8dab150e2e2409b813904de4ba464d49cd87861f143e1864b096a115422d86510ce20ffc37c88bd87ae124a3f2c0bf0f821f0c65383530bf2328c36b83e901ca1edc32083bd0752062c5c481ff0896273476787870b7a16d44928ebd0fca12d445e8c97099a12a24e6c5bf039635ba225c3c3023a1b348ce43739bae39641958e2286771f0c3e08b4116762c543a58e58836f1b5c1de83bb076206dc0ed844b00ee0cec1428a9f07620ea419a8077108a13fc05f87c30f82039c07487cb06e62d045628b3b162a1d2c0ca8df889ff1f0c3e084fe908b1f0c3e086410bc6177c33786d30ed90dce1d883a9066a19dc1b982090f861f043db8ca719462e242fc83530f16180c1bc818b126207bc3f1c7e310890dce3e08bad1bad0cee2258077017e0ec41de81b703b6001436b83c30f8e1f143e1864b0c820ea457486510df22ca433b86a50cde49242f1833b07fe100406e80e701d21f2c4e68b4f1aba1f143e187c10f6e191c1de83b706e6060c0438a271452283c4dc858f19912d3e3e187c118222d3c603928917d50dce10480e505361f143e187c10f6e191c1de83b7005a01640bf815b04de307426d8087020e3044607880106a648641b94c1d8f8a1f0c3e087b7144e28a450783030b1e4a6a594c0770786192c1de83bb091e28544ce8c51023203747588d7107fe119c20e8e7e95d301dc1d883bd03b61f043258add091e28544ce8c51183a037406d8ae901ca1f0476886af16512b763e387c30d3d112e1d883bd036e076c3e387c30c960eec1d48115144601ec4ce8449088a112c14a8add0d3e38fa56ec3b1077a076c07287c30f8230dc5a0867b15b930de1de92670c960eec08a80e50f861f0461b867b145230f46708087019a353261bc0e50f822ff45e48b4f180e1abc0c58dee933b1f1c3e18a150d4a31444ce4c1d9bda072c6b849cd81ca1f0c3e087b71682273456e8adb09b60a9c33d8c1d124e1f6c47b86be983b1f0c3e08b410f6e19043c587850bd61d142f18b3a981747ec35f4bad831e06245d44a9f87861f1c3e2866707fe106c54f4b758656474254fc64b091a2a7c59ec22325252a7e1dd83b118f20a22511c3bb076227be658827e8f971f0457487c30f8230f4618928b183906de3e387c50f86192c1de83bb076206dc03a811503ba1f2c50a899d164a323c352499d8f820eec1d88d71050a25ee41889cd011a27ba418c08901162b723e5c0790c9601d400287cb24920f0c325864109820ffa3e5c64b091a057e1e1841b07c903963e387c1077a0ec40af80e503ba2cf22e3c41d00b113fe337877081ff1a946288d7081cb03fc07281330f861f043e38d0306a617e40af899d0f8a34043db864b0c8e19042e38ce325b22a7c2c9830d10621b5c27f92a92492123c24686770a5a1e2c49387db121e1ccc381857719da152c2a684011d2d13fe10487c30f821f1c68185f906a6171c67187cb09fe07540af83bb07620234605828502be1f043e382090f86340c2fc83530b8e338c3e584ff03aa0234605845d25b22a7c3e28d010b260c340918c6110621b5c07281330f6e0edc1d4867718f21e2c11189270fb6243c3998703111b0bf411c48318f821f1c96c8a9f02464a5c63044ff8f821f1c96c8a9f024631841db83b109fe20c43ed890f0f821f1c96c8a9f0f8a34042c9830d12f521766f3846b1aa91f2e07f80e502661f1c3e086470c820ef41db83a9030a07fc5d681890316329467c85e30ed24ac22e3c7c10f8e4b7207fc0e502661f043e38647077a0edc07f8ce3024a4a6207fc0ff10ba1f1c3e085c719f2175c03c80e50c8e1f2c29987c70f8226748f347cb8bae176c09987c70f8226743238641077a0edc1d4800723ea05fc2998bad153e04dc09c826f19da0bf42ba87210caa107422383e281ff21743e387c10b8e33e42ed807901ca04cc0af899d0c960ef41dd83b707620ea408c922514462a7c07f91f5175a04dc09c826f19da0bf439086550ce21134223828519ba03bc50a8c510c57032c6ce40ff8f8e1f0407f8ce30f821f1c42e8079133a004428d87c10f8e0eec1d483b1076e03940999225153e192c1de815f0232288c42e85c719f2175c3158ca9006e346c69c808909f24aa44608b750f9634c444683d48c57191c1ed85328b8f1f1c3e0924b0bfa33b407281330c8e19042ff8cdd07520ef43018bad040612d42ba84f10f86340c2fc885d030a10cc31580bf01c2288c0758c37053249a43f288d30b8e1d142d4811f00f207240e283b1066d49a607281330f821f1c10483bb076e0ec41d487f9020e00b40b79225153d492e3e187c10f8e340c9258ca50e9649a2925d24b07620ea419b437386060dcc1cf526990ba061421987c30f821f1c68183530bf21f1468087b7076e0ec42e288d30fca24949718786a49716a407281330f861f043e386470c820ef41db83a90ce61dac36786d305fa15dc1378ced027e4a6242ec0e502661f1c3e187c10c820ef41db83a903fe2eb442e8cf903164b6454f813704de49a46fc867324961daa934c7c30f821f1c68183b10752) (ReplayFast.packedGroup 6 0x289c6738a5f182202940928b4094bf1f043e18ccf07ba03943e382610cfa1a9476989cd1cfd289e1ee86470a71029e3e187c107ba191c0538a26947b0f743e187c101ca0ef432586470776136c2698a29199e045402880a7154a289e5a088f9824a23e2152c0e50f861f0415282a7177a014c514490f8f861f0432586410946243a4e6c3dd0f861f0432383c90a4e23e24bdc7c50f8e0964336491187ba1f0c3e087c51a0a191c1db83b105ce14e463186dd19cd243e2618ce091f314e467348b591d22002411c2a709b604121eec6d70f861f043e28d050f8e1edc1de83b107ba22d4947890f03ba2d044bd8aa5061a164c39b891112261ff447c88231986199a411c209005a03943e187c10f6e0eec1d88a2900ae0a9c26d92a304be208c084497b97c60f72487c3dd0f861f044878be31549243e03e83dd005a1b5c3e187c10f8a341407287b704160c342c987371222244c3fe890f18ce28a2487c7c507ba4a3c3e380530ccd22d61ee802d0dae1f0c3e087c51a0a267c07287c70f6e0ef41d88007002e004c94981dd1682082445a8cab0cda135c2c78049008a2a94514830d054e1cdc48889130ffa23e408492a3010e19dc6368c10916b1f0c3e083b1077a004c0ee8b410412005401686d70f8a341407287b70776012c0238aa514520c342c982a709b61cdc48889130ffa23e408492a31047021c33b828918210f761de864b0c8e0edc1d88183251e25ec1ee9293086206dc411801905b9208e3e087c3154a267c1de8647076245740ec8b41024a339c299811d0ace0044737816487bb1f0c3e087c51a0a0ef41db864703062a942c9830d0dae1edc39b891711d2208c105897b026605dc94789111226238c4878929116a267c32583bb07620f24960847707ba0f5c66789cd03ba04645a08a29024600d40448c63177a489c07f49cd81ca134c3e187c1133e1edc1de8641076201f48ae81d9168217dc31d84710866177c67e85b10b6e37aa1eec7c30f82267c9478477077a0edc3238183154a25ec1d88ce707ce04945a081d903ba027408d83dc88ef0f641ed847692f74a3c4bd841b250a4a4c1db83b1049e0b724bdd28f0f861f041de83b70c8e060c552864b08624b044bd49b98f8a1f04392497b8c8e19042ba87c50f820cec364872486771f0c3e083b707520cea493c5e9240520de2378493199d1f86185830d177a0154552433b85fa0cea3edc07115ed1c3636691c28677249c64241b78fb60cec0db83c30f8e1f0c3e0864b077a0eec1d881dd0e1a046c3f08a150d4a03fc4bd8115023207cc00887c112f6005c02189cd1063159c0b247e187ba20da07fc7c70f8603fc50a43dd8f8a1f0c1db83b100220f7400e82dd0e011c363ed83b1077a07743f088310e1a09bc1db83a9106e0bf436487c50f861be41eb928c90630ef41db864702fe0ec40ee87c70f861f0432583bb142a1a946288dc11ae220c44e68a03023234ec0b789b894070f0c00b841d07c527366288ec10f82191c2998e7f0a3e2cbc0468bfe8fc31f6c19d81b70f8e1f0c32083bd0752047c9608837142a1a946288d711cfe119c75885d7037e2734101470d8fb60ba4920870d258220dc50a8c510f861f1c3f088378c961234249867115b91f8635292c48e1b0ba492083bd076e191c0bf83b103ba1f6c36b80e50f8a1f0432085770fc2249c501867b106e2cfc3868b3294071f143e08c0f18021c363868a02906f0ba492086470c8215dc36b87db07620ef40ee83b702fe1f8449383c30f8e1f143e187c1106e33c4092813f19ca37042998a270d49249e3e187c12576280c67948378f6e2ca23f0c0e50f8a1f0c3e087b714be28f45518aa515362b141a885f9060619ec2c28c830f151f6e19d81b70dae0f0c3e287c30f821edc3238641077a0eec1db83b1050a09fc33b81dd141e004408d811f153e05fc60e8a3d15462a942fc83530f16249c3ed890f0fc209bc92083030aee2a6c56285850e651f863e083bd076e0f0c0db833b07620eec13f8647141e004408d817f03ba2a7c60e8a3d04121f0c55285f906a6061414286770dae1edc3c5892f0fc220dc0ea811f0c960ea417e8ae90d9200b432a81190d2626e40448a14953f0cec0db83c307620eec13f8a0f0022047c08d87c50f860edc1d48db71b7a301c1d883bb050a191c32082e9248215dc11c9227164a2a7c9494c1d82da0ec41dd827f078606dc19d8a0f0022046c08f83bd03ba0a1433b86d70f8a1f0c3e087b70c8e19040b78ae904de490409f857719e633c45948b3295d30ec41dd827f141e1f143e18647076e0ea417e86c90df61be4913851b0a662ba469c92cb1a59301e13782fd175b1b24965851b0df12d3e4978b3b91d220da594c30d18fd2c56364865495d3107402e4ac58f8a1f0495e4a9f87861f143e18701144f0f5c2004a0f845200749494a03827e372a19dd19f067522064408b3b162a06545624881975a2e240c58ca28fcb0f0c32a433b87620ef40ed81b707861f143e1864b0c820eec19d8a030bc617841b986cd0fca1bec37c850500220054114888102322672501c33b07620ef40ed81b707861f143e187c10c9619041dd86cb0eda19cc33786f90bbe123c14284fd0a0a26742008011008e0462440c64b088e2b7496084928fcb0ec41dd827f01ca1f0c3e08ca717d619ec4408e3f088e)))) (q (q (ReplayFast.packedGroup 6 0x1e763e1879c8f6b1f043da47438f8a1d0a329c11d0ca507f610781fc8403083c10047b38f821eca3d8c7c10f611ebe3e087ae8f371f0c3cd47998f861e623cbc7c30f2d1e563e18794922b085448a46dd87821b72283c2130a0d220e122839f11062146489885091130e7c31d92371111314628d84f690ff21fc1cf4c3d873e222c4444c3783e603ba61ac06f021602da60ec11b03e649ea551c10b01dd131603a8aa2897f131431f84be983719041d883a90bc60ce452f485f926a217a608c2330ccd2f8e32d8eec95ef2f8c3e287c115ed05760ae82fc91631d5490388b08fa31f440014a9b82c61c840b248018f861f044004a5f94be2a7c54d4c0f81ca1f1c3e18c0e95371f0c3e08a9a981f324c3a48cda81ab03e406a4c078f861f042ed86cf0ed530062d4832123a12ffe168821a81b301a406c4b6f96de032c4fe4b5796ae032c4f94b9d973a032450c4be38f8a1f045f191a904dd2f8e383870f18e12f162eb845a9787248c3aa4af795ee334a5dec7c70f86308c33d8c2697632ec49528dea976316fc2dd8de696831f1c3e180e519ee1d2464e4b3f8f421d52599c06d165f170421f4b29a5c249fa592ccdf184a1ab466c4af798de1c246684ae98a661be256ec75523f213ea562c11b03e605aa552cc1b0e9230d2551c1f301e92a7e3a6874b01352a6e52f8cd70e92335252fc7c30f82324464b8747192928f65e286ab178528a65f4874918091ad66bf846b1db11abe35a86af01c927c64f88a1101a2275a4e6ccc1197e19ec5f949b9942a1f1c3e18cad0fef1aac5f6867b195d03660f0802701b2000c8dc87f68dd71bac32a499d8c2e1ed24bdc61d0ae5245627782bd022d24461b3879a921f139432746bd8f7e1af247dc21302b2080a47cc4ed022920ee14d86ba906f1f0c18c86f30e85077610881dc8fc30d4c3c446dd802e4ad2283c15b062607621eec63f091d0ef62cb861b09be193a19dc63b259e07c20ccc00323960662152c07308a907662cd817e813720dc152809b00de02fc3e187c1133e03941de83b1067600b4085801114521f8410682a709b6041c5a087f903b2498c70c81ab126a06146538bb119fa20ec1b7860303dd0cee1ee83b707621f043e18647067614e467387c51a0a23e436e850691f31f043e183bd076e191c0c18aa507ba0cec29c8ce7054a267c1d88d43024a05bc5a08dc722ba0762152c33b0026006415248378f861f0493f87e116812006367876c8fc30cec1ee87c30f82191c1db83b10a72339c094850785c2318a19dc09b017e1f0c3e080e50f8e1f143db83bd0c96191c1dd83b70762200c283833b00de01d403b81db168208243f0811914520a9c26d88370cee4a8c47f88e91002041c4118089199e060c5528037024a32ac9278ce6906f192c1dd83b1050a123c4ce47e188561992283c3dd0f861f041de8647076e0ec400b801b003a077417381831682318c0918aa486771f0c3e0899f00221f0c3e083bd0c8e0edc1d8928f0856060c552833b19ce04945a087e103b90cee1ee86470a6a141c280811d13720cea27fc84509fd200e3e387c523a918ae13f80a5891a1a9204dc0a501364a3c212841b054b0f743e187c1077a191c1db83b105ce060c29c8c63154a049c67340a78616091a052c09b0f861f043e287c7077a192c1dd80a51452045c2128664814b026c0528425014a005407b825f00b502960528019014d03fe36891ac814f1f0c3e0807d014e32ac1de83b70c8e060c552809b07ba1f845a0812519ce106c29c40a78f821f0c1de83b70c8e060c55283dd0f8a34140728037100627346a140a58f821f0c1de83b70c8e060c552821707ba0ec40ee8b41024a048c6738c630a7202940438c1104464a12052c3c90f861f043e28d0501ca0edc1d48d1b100600d46558bbd07ae356407f409b8f861f041de8647076e029404d8183154a32c4053409d890201cc05a409b814a1f043e1864b07760ef408b8a2901362d04315864701ca1f14682807d076e060c55283c9100632ac04e87c7054a199a401c59309b60a9c106803702121054401888b115118ae3e087c3077a0edc3238183154a0f7447c409d87ba1f0c3e0864b0c8e006c00c843112224a04655409b8f861f044cf809d106e2ec404d862b002120de3e187c1133e0ef432083a9040608048ae862b803602b40558a5f182102763e187c1106e32ac32583bb077a029408b8a29000e0f743e187c1133e0ef43238641076e0ec40c181d9154a457408f81ab006e14d42ba8cfd1a72339c2798cf281371f043e1864b07760ef40528117145203943e3864100e6026c04e84bd18221a946678ce10cfa18aa41bc0a50c8e192c218801b0fc30f743e187c1133e0ef432383b70762060c0ec8aa500e2004408f81c305c2339c0938c62854b0f743e187c1076e0ec45a081250246339c63183d705ce088c05e40a787ba1f0c3e083bd076e0ec40ee82e71682048c63140a58f861f043e28d0512f61f844bd82a5085628f43e087c3014a28a4106802d014e23a44008107021220dc47d88fd122a1f1468287b7144e2ef402a825f154a164c4888736906f01f407287c30f821edc32586bd0d7e243c33b88371ce9289e11e9284814f1f043e1897b054a00b43e28d0510aa09645de830b048902964bd842b0f861f041de864b077604540288aa5014e) (ReplayFast.packedGroup 6 0xa9c26d8cbd91fe1afa65dc7c719761f0c65e86a525422fc2987c01d07c54c361b18284a617095c11c530985621b1a5cacb9503122c8a6e5c295055a08e26c9c38d0401015602a8dca9b2336446c9864ea60f1b4c2ec9305823e145a654cca901e94c0e1578118a6030a2c66152ff893610ea97ec16d00b94bee1279297047208bc18792f9870e0bf297bc40508011fce0fb829301e9024e04987f311654bd63c39295248d4bce2a584f69bcf0ba46f352f188ca0f5421e851b0b52145a977c2e904714bb61278238a5d7097c212929f045a0ffc15b8e96a5d3146c28852e58bb2047c8e152e3804e32523edc3c70fb549ce1e39272a5c31f44414819aa5bb0d7415583be9adf35bc6b683bea5b71b2c37b8772a36315cc0b243cd879a2244427843b092a46c420152d98b4205fa967c2b70d8d4b1691a8736a57b1e042f58888a57713841ff52b5909e10f2958c53b08054aa66798cc8a54b152c94552a380324682671c54b19c50f361e68405080246c629d91b0a53f097c2128668a53713dc94cc4050a76100294bc24f046d4a3626e84c0a5170bbc672528988563612940c66924ff0ac474b52678ace49d420084df24cd49ee01187cea4d311941ea52678802470c21085ca992b1f3c8d4884f1929498e163924f90d21f4205ec0bd000a02e2925c6d30a2e14542aa85caa4930e1c14a52458c3a1ed24cec7730eda0e2c4ce52418eea1dac1ad879ca46f179c1ea522580260172910c3150e85487e20f83fea4330bbc163441d883a1002906c41f0842172c8e1855f0c9d481e2d485170a36480e67983d4a3f714b41f351f587a2325664a843a8b97172c32751d380360f8a8e5c52d0a2a001c1f351c38da614628dcd1af07a146c627b88c51182213c8d7843b192a0f328d6c40507fd46a667983d0a33b095c17982389f3f008c3e84de785920b0a0fac11b1bce0bcc0c1816503e607d42604e9789c21b1a73ac43f1c33482427c4df984a608da6f7c0211f3d37b60df82110c9d37ae29084f69bcf08e40b38dcb84ae060a6e3c2ef19f1370646384f69b7b0f9c28d84f89b6f10141e64dab8806100424a8405236210ea6cec41707fd1dc620d83fe8edf1dc4328876e9b0b005c9214d59891e0f7a6aac53b1a593536409814e9a87475c27d4d3b90860e7a69cc8bf11b534b620d84009a0b006c92185950c9d340e2cc87429a0316a427d4cfd8782195267cc2d1058533ce8d7800299e30ba4676c23d0471339e01087d699cb05bc011814d102e1f42671c2ef192d338601087d299bf1f4c43582c299bb1f5c459843a86230c4417e4cd38662334a66cc8db114a104a66bc2d305853356274811699a70ccc1df4cd18eae1952667c36703b909261248236999b237c4324cc988ca147c1ea4cc385d208ea660c43f197f14ec657c495080532b62de83ff0802125429d843f24122412655c07503e61314654c0ef05220462653c0230fa532968ec884c99370b3c6424c978a420b4c9644c95880a324e24a83fe9923147c4944091804203e43e787ef0121323e1688c858586320e8e2822098ff01c400d920c98f30f0448e4c1b86ae0a125e2c51d09ed298e473893c8d031ddc35b8680947f00741f3490b8786242a49ac01d046124a627b91e307a92476365865492370f0c8ae491388d610ea485c01922b924162de84fa92074a7446d48fd8f763332479c7bb253523b62f692da91d70f1c92248e98e8a306a472ca3f14c5237603c8bc490771efc41d47e18f761f8246bc7bd253d222e18b921e8e6f1ef439b47358f7a1cd2398c7bd0e61075610481d48f4b1ee43d247a78f721e9a080c20d0201040e10681028e671ef439947858f761e12084c20d0211041610681048d731efc35c46bf8f7e1afa0bbc20b02ed1e1e3dd87868f171eec3c547838f761e0a3c4c7bb0f111aee3df86ba90f7222c43d4839911620e2468c8e911ad229e47488d090fb23a4453484391d2210a3ebc87d0fad21b643e886c905b21f4416481b90fa206a407c87d101d1fce43e87f28fd721f43f5482b91ba20aa40cc8dd1031203646e880c8fe323743f848bf91fa22fa45bc8fd116d218647e8860919f244c46748a39226228a438c91310e1235649488d491a724d446948e391e62412414c8f31051202e479880a91c3242c47647ef92161fba308c91d0c210aa648e82a88fd324743f448df9236240a31dc8eb0c75236e472863a910f238c31d488591c218ea431c8df0c75184646d8610873f221c1cf47c9910a0e7a154c8630551000e3e480028faf1f5c00147cd8f9a000a412c3c1104907b610381ec83df081c0f74107841a041a0f8c20703e1301e3398c0691f7187c47d499d8f822672488c7c3122123e610a88f8813b006c04e41d9842607621f2c01d07c90a961e282a488ef0f0423b4823841a208a638c7bf254531b62ce924e98cf13949244c63862e488208cc2150231044e10a8112822308540884117842a045a1f1c3c107c5045610a811483b708440ed4457878a115a101c20f040507fe10781fe8d8f1f1c36343e187820f821f3c3c107cd14561e385148a270f1c2894511878e14421efc3c107bd10061e1840087ff0f0c1ff4517878e145a28cc3c70a31114e1e2845288b70f1422d41838426060a0bec21302f905fe109817e88ab0f1422a4459878a1162630c67123a5)) (q (ReplayFast.packedGroup 6 0x87a026c7c50f8219443e38a230cce013440182330e4e217c4f9865b0cae3a7242fc7c50f8219443e38a230cce01341dd8803075208cc3938a5f10be192c32084bb052a199421588e915ee3b7c32c8ea491d31f143e087270c96191c320857b0ae604744128cab11d1297e3e287c10ca21f1c5118667009a200c11987270cde2f8c7554a2394be117471587c50f8e199c0268233196208f43e187c1153e0984511869e953f30846ff4a5f8f8a1f1c333804d04661f0c3e0869d144719443938e510cae391a50fc9e11d0a287629385211cf90a363e287c30f82316c62e828d18bd286e32084fd0bb928663e287c30d921be428d8e3b2596388a27fc4ff1c8d285e8d783d293e7217c8e68eba93bf11741e8480187620ea44008c070669277616892c690bf19c43e387c313b9211625a829482bb350c449404d809a19c40ae47cb80d21f4a36fc6a718450136026866f02bb05743f29318809b39640268e468c571f1c3e18aa486e7011c08c41f5a52a22120dbc6571ca101363a289f502ba4c641db83b107520cdc0fa84ff036e08ec7258cb10c560b7c02641f587520ec41db83bb242e38d43a2833702ba4c643e287c30f82190407f8bb70e4a177471d82e90a7616ec5a091d109f6232c43682c3059207d442f86fb1c9507d635689f2809b1d141e1864b0c8e19041db83a905fa08dc1b99275023a159c26084010a3201bc02681f50bc50dce04d874507620ea419b87c50f82192c32386410a62177436f86af14be130460e83731762328a0dbc7c502ba1f0c37c9319076e0ea411d81b705fa125c323890b108a112c299472197fa1f1c3e287c1164909be2dd84fa82bb057413786a98d661aa4072426fa632200c13746df8dbe1c8461546df8db21b7a137c23b05d209bc0ae87c70f86194434f826113be1f2a36fc6df182d277e4ef8e85196239746478e0293bf1b2c3648e8b0f423a1a3e5d319046e08ec13787c70f86194434f869d0f8a1f0432083b707620ea404d8c3b13be285c74286cb0d9a06dc17e8483015e02c448d83370bba1f2a50bc6d70db6318c60c49df8f8a1f0461d809b0d92318c4ef8e8493eb200c98c49f38e9230ba4f1c8031d152786725851d1c75277e36d8c1884df09bc3e187c70ca2277634e848314461a7a41dc4050cc9024603180908e431b6c60a44ff9cb21e84728426fa6320f243e187c70ca21a74325848d0d3e02a413d82610c8209bc27f84c108061c8411d44ff8f8e1f148db931d0f8a1f0439582e91c46326c6ff426fa6320f243e187c70ca21a74325848d0d3e02a4057809f10760f0c008826f07620ea436a89dd02360cd427f49dd876e0ea417e823a90770f0c008864b0c820ea43ed850d023a07fc20180ed098109be1e4826f092f0edc1d88bf884df1f0c3e386510d3e0f2459e928482bb1f0c3e386510d3a1a7c0ae8eb518c23a0466182371cd2098422e87c50f8609bc76d86cb0d9a3b8c76284970a361c041648223190a384224bc3d5112e224c43691d7058e2a7c27c426f84c2323c6588e1082bb330c21993190cee1f1c3e2864102ba1c0c07f86cf0d923b1477185dd1cd23b6c2dd849704de217c1bd883b0e920a348e88cf50c0e136c98b91fe90770dec38187c70f8631ec67b872109b633a441d860711ea24cc8ff485f8f8a1f0404d8cfb0db61b643bed1db058509be98c815d01fe3b143678ee30b7610cc32085dd0f8e1f0c328869f0d3a1f04325885f143e1df4137485fa6321f0c3e386510d3a1a7c219815d01fe3b143678ee30b76217c73486c91db619042ee845d0f8a1d2414682c7143621ac8f591b52636125421c485f81fe190436785dd0f86192c50e8c7b0efb4a1c0548721083a123224bc7c50f861f046188c2d185e0a363a491de82bb10cc3e387c30ca21a7c34e93190cee1f143e0864b0c823b7c0ae84c11b4247ac11d8403263e04cc0ad8161051a125c4f9870513e9125e33b87c30f8e194434e869f0c9610cc320815d098236848f593190476100c98f813302b605841468d0d0f8a1f043db885f092e127c06889a313ba278c4ef89e106f60c342c9877c90bf19dc3e187c70ca21a7434f864b086619040ae84c11b4247ac98c823b08064c7c099815b02c20a3476f87c50f82285c3828a188efb0a6c41d88f511fe2404499877c851b1f1c3e088e516a203345ce837b053203245cd84db0d7623d442f828c96a334343e387c50f861edc5a88497093e2d5c065830d0b262d545ac82a70d7623fc96b88e702ee17e407c8aab016235ca5a8c7c70f8a1f0c3e087b71852308c6138c2509b60a9c35d88f511fe24044998b51061a164c307837d0efb30f4473877d0f4d4c7e1db83a905f9057698d823704b24c6411d87c70f86194434f869d07860edc1d49287263e4c8403780af01da05740085321a63210cc3e387c30ca21a743258d2d09194c7e98c87c70f8a4c761fd8664a6374c643e387c30ca21a7c34e83ff080608ec11b931b00a64a1a98dc641075203c4079807502c207fa98cce470cb238c2749c6591d2528f63e387c114794c5e41d8c33a53a24ea60fc24d046d2ff635787c70f8a1f0461986ab18752fee337891c97931aac60f462b8f8e1f0c32583bb076218aa51ecbfb147a2f225fdc6af0f8e1f045fd86ad17f94c5633880730906115a989c54919214c463388456a543) (q (ReplayFast.packedGroup 6 0x1f041d88b29034a069c0ee876f104a004c0558a5f1a9205bc548867b14b527860998641075207fc3e187c1151e27840d281a70edd278654781330c820ea4101828d14d607fc03a8ce918a601341db83b115ea146c36c930713c23a148f6801b003a35dc1738c4c95eb1b7c614928315e9314e026864b18ba123a57acc230dbe1f1c1db83b118520b9c57a867915dd30a600c801d238e317c58d4a8f851a300c98c8a8f01fe2eb63828eec951f0a3477486db0db2308c0998641075207fc101807514d633a42ee8a8f10d62eb40e28cad0762077400c80ab18512eb61468321058a39c2547c80d026129ae0998641075207fc1db83b10342047c0d88ecf1ce22a3c5d682e114d52a3e7388ecf0266191c32083b707520bf42bb8eed05de152c57e4a6b8c8e14d477486d90db62bc205cc1330c8e0edc0bf85f9026619041d481ff030a308c14686df009a1f1c3e2864b07760ec405c848f151e1b643c3892f16760754092812908d62a44535867b2566296a547c1330c820ea40ff820301720134325848f0dbe191c6308cbb18a600749498c5f0a72312c0918a8e98a70134325848f00ea0a3498c83c30dbe004493981b10d6a314c3238ee90a6a33d636d8c4a997731840998641075207fc101807501720134325848f0f8e1f1467a9291197533d6146931907861f1c3e28d7f0362331c0084cbb8f8e1f1466386df184611ac0998641075207fc1018075051a4c641e18647076e0ec4008927303623b3c1708e71175a15dc776854b1975331e113866683631f0c3e081b303621dba630c1330c820ea40ff80b9009a192c24785f9030a308c14683bb076e0ec41448c290f0e24bc59d81d505ba313698c8c4d18a7200c9494c4d8dbe308c2358e1504d239ac5e84c298f8e0edc1d886d70db60b9c6148bdb0cfe3132614c6790cf62f4205cc5f9039204cc32083a903fe0614601828d00fa07544178835167647dc3ef892f0f0e1b5c36c86db026619041d481ff040601d4611931907d201343e3864b076e0ec461480b90916006c05980e107fe0f5c17084ab98c2315205cc0bf0f8e191c1db83b1017602e400d801901c214e41738c5318aa182c26686ab095530a60998641075207fc101807518460a343e38647076e0ec46148cc719d2006c00c853905ce312c33c8c5499d3484498c4cc7826619041d481ff040601d43e187c10c8e0edc1d88007036606c408f80b50ede0b8429a810b14da05bc6a44c2980fa02fc3e38647076e0ec40548cc7023e30a4170853510463152663c64b009a3176412848a9853191c1db83b1023e0b8429a89f8982f07544118c058fbe20d2601d3190c9601346118a1517e7200c2454b9b82e22222146c04d26322fcc5cd87450c820a3460185dc851b1b7c98c804d17e62e6c14685bb1d82300e07f8c16851b013498c8bf317360edc1d88cb11c1e195c76a80ff1d82399c5d6828d1da52fce5cd864b009a4c64401848b142a1e845f94a15984a28525f9ccb10c96013498c880309161d1432083bb076230a414089cd0bba03fc72849cd8f8e1f0c4e68bf3180a19e4601428d85be0b441464c299736192c02693191006122c3e386df0f8616ec62e80ff199630a262ecb9b0c96013498c880309161f1c3e192bf185328543a386a7198d273613087c70f86466c4e64b9b8c96013498c880309161f1c3e28665080a199c11e87450dbe19046148cb118ba33a42328e111736308427885bb04c217744e64ce9a632200c7404c5da632200c74087c5263230a4325804d1006122c36f87c308ca285462e864b009a4c64401848b0dbe30a42328a150f8a1f1c33386651962101411e8e11184219ec3828cc4975b1f143e18bac9997013476084651cf913d665f84f49987004c3ed4c5d8e0a332a36fc6df18b932d644a83d28dbf3ad40268eb10f86191c1db83b11962200c7048e790dbe195c75d80ff0d9e1b2475785311cc63af475c82df0ef20b4428e8c568dbf192c026880309161f1c3e286650cce3ad475887c10cae1aa475d87270e4a08cc1fd91f30d621b7a61bc075186d32b6026864b015a123a646cca103122ce263dc5670a31297e0268a5f1db1316e62d8cc497df38ac0268e3f0f8e1f0c3238e3b0a66147c5f78cb90cf632d2630c67b17a927363e387c31399317e1dd83b707620ea462f846b1aca119462fc04d1cfe119c6b84c35802630d262ece931d69316e3e287c3199619ec5fa4c3b8f8e1f143e18cc7198a1b6c6264c318b7a13e2617c06d087d30b68d683d2985721a41614c29809a3b42613cc911d092dd62df8b74984b039433c809a9847013471f4c198f422b7260bc6571da91fd603480270fe9301e03c85d708b12ff65bf8b67027e290a5c4c74717112fe603491a897c7142c2014bbd80e6120422b4bb78cfa19ec6464bb18d522ef24dcc04d0c960eec1d88285091e357423589b91c8d2e762508e4697373b7c07f8ec496b335446728d1a96af01b46564b5588ba280c52f4b518e061e925a0ce3f1bfe09a46ae4b3d86a62c96044923295ef0ec4037807503b5243648689330f4927be00a89ee954b07740de4a9f8f861f0432083b10bbe48543b74a5f9d7a11947454a2384120d3c046923293e707b43f1863a93df0934116404d809a23a6202928e809b1f1c3e183bb0762288c026869f0d3a12244f7485f85ae) (ReplayFast.packedGroup 6 0x1c3c38180ab02661f143e183b707521c8433c82fd19011c866118477015601343e387c50f860eec1d88cff0cfe302465882808e1b14ec23b8c23051a4c6439085410e1a03fc40192be8e1b3b3c3868ecc8e430a3429d87212632100c6118477184a181c36f846908d6118405587c50f861edc325864111ce236c49e87df0f4a0e541be837b098202fc08287f70cf230e40718a248fef1f1c3e28bab01c22882390cd131a221c363e287c1247511de98c864b009a2fcc23b41af8f861f0432083b107521abc28581ae8db302ac325864107760ea426082950e4112ae32083a9040607fc0d8882488ef02ac6118a150f8e1f1466283518d4e391a114cf9f102e05220d4cc23051a35fc1348e1c834b20ec1e840ab834a300c099828d009a192c3238641076e0ea40d480ab06a2122c23b86c90d9615dc17e8eed14be08a223bc7c50f86191c5744351a6321f143e186470c820edc1d8801d08ee0b7420086fb0d9215da055d319095606940d486d9000e0014055931907861f143e086cf0e4e195454f870d06a206fc3b481bc8e1b06a436c86cf0f821f14392853b0e4e0ba461186df0e1a11946658e5d192e3a12386c1a90db21b3c3e087c50e4a14ec3868c271d911c3632385310c96013424587c3076e0ec41708a1d19ea32e236cc28d009a1f0c3258647076e0ec47748ecf13ea122c2988e8b14be147465c86db05c2312a255c80307520edc09982fd035202ac6018c23009a192c24584ab0e0a4afa255c6470a6204cc320857704523b347738b8f1966051463442298e0e1c2463541a998060a3498c80ff03521b4c5d641a987520edc099931901fe0bf40d2823903521f143e186fb044e1c320d4d319034a0ea41db813301fe0bf411c8803047a0a343e387c507620b840d3866519620fec0d48e711dd2387452f8e8b05a6149c95741a9834a001c32385390a2e192c026848b26320f0c32a80ab1806308c3e183bb07624c1c3b48e47050249940d487f7147a30ec6f841a98c8e14e40d28c230dbe1f1c23282291d0a1b6c36c84aa834f001c98c8647080214541ed8538834b02ac0999319009a192c32083b70752069c0d488fd034a33a450c80ff13c20bf40d7850b08062a3c2604a19980628640d24ad98f8e1f1460880f494632abc09c8a3094332864549c7051ca128661d483b1076e0eec90b8e3b0f8a1f043678a190e4e1c947258a9185d214ec64b4a8f8476038c5f980b494d7200c52f4a3b963e2e440c48c8891fb06941dd83b1009a0a140d381a90c96123c67480ab051a0edc51d8a7311fa29ac5a086cb05c208c2539cc230dbe11ac6ae4a6ba632069c0d4804d0c96123c67480ab14760eec1d88285051a1f143e18647076e23f45a0823105c21be4401853291fb191c1db813302fe1f0c32083b115a22fdc5a58a5b061a164c09c8bf10aee1c0c47e86d70db21b6c29a82e117a928ee36989e1035e0eec1d8804d050a192c2478c230dbe1f143e183b70752141419a86f907ce0b8462f8231147a374c5a08dd9059e2f420d7c7c30f820ec41d481ae93c3047c2ec81be835304cc60180ab034e06a40d289e100ea26e632586410982363461186df173a26e24f0c3bb07620134142864b091e018461193190dbe1f0c3e08641233e1dbc2ef80ff13c228f42358d7b0e0e28ea51ec7c70f8628f45358bb7191529ae3e387c3172a19ec5c98189164128f65f28ad103122d2a4f0d31901fe278251dc04d0c96123c61193190dbe11ac62f8d7b14061c245ac4a1b95522d340c78b48941f1b4c35741a98352391a357c5df035f0cd43b741ad89fa177a0d4c06f180601340d48cb1188106a61dd83a9052a192c32084c118464c640268a3d035a2fcc0d441ad87760ea414a864b0c8213045d88c22834f0ec40d281a7035a06bc93241a98d5e2f1c0d441ad8f861f041d8876f035a49920d4c7c70d5e2f220d3c1a526320f0c3e187c1034e1dbc00883b1035249924f0c7051be9069e98c83c30762496c00841a5851a3962055c133051a1f0c3e08641075207fc05581a5034e1dbc72c43518762006c0ee40aba632200c05540b982160162055c0b9015604cc32083a903fe080c03a828d009a1f0c3258647076e122c1a88ce9023e06c40bf853314be2a4c0928cb886a3191c1db813302fe192c026848b01561f1c3e287c304522a4c1a88123198e313a1a8c7c3076e0ec409182dd189d08a632383b7026605fc61186df0f860ec42328c5f0032004c7018d3102de125c72e82e1059e29ca05cc0ab026619041d481ff040601d4611828d26320f0c36f804d0f86192c32383b713ea122c5918a5f08ca317c0d8801102fe004c51d816f1a6102ae0998641075207fc101807518460a3402687c701720d341a8835314d6278467480ab18a608a48f68ad10cf22b62114c28d0dbe283c52f8ad115de08a424b4a0f8f8a1f0c1db83b10d961bec16e8019141e317c56840b9826619041d481ff040601d4601828d26321f143e18647076e0ec405c8a6b19d2314c4f080ab14361b2c37d86f9100614cc07f82fd05ba089c11c4a1b8dae4c6450d8803030a0a343238a5f1d162c7c30085eb0f0e249446985c309e214cc28f8b1a94370a3498c87c50f8619042ee80ff25821b347768a5f0df21c1c50d8b1c815704cc32083a9040607fc03a8ce918a6308c14687c70f86))))) (q (q (q (ReplayFast.packedGroup 6 0x2eae2df84f8973b16742ca8400972b157c201427784f209cc0db427184e209dc0db4b9389ee2e3e8f183d296b301dc25a845696ab19cc9114b4d85ee08ea5a4c54909ed245640788968227093c5948915022613b43344b418032093c594822d122a09c433484ed022d2ca61268015252e08bc4f78b2184720e1c187804c963b0c4c11c4af787161eca113c227046d2bd6127831504712bbe15780e302292ba628e88e895b30e3c51e4aa18ede1dd4365879c953f00741f38459261e167430a84df05192a761ff84031433184c50c4a958ef21b92549c1f50f0d2a3e1188317045929ce00a824d14d708b41ae822e94bf18843d94a4d88120f4251ec6210f69289e18d8162944b05bc0204a218b76285250fc5d52385287612c82369433165c1a84a15887e482427d4a0f88320a324fac38902c2278e30f8202897f0e2431184bf0982080c26f81610801273629383d29373093c335491b89f2243e40788ca91fb08541098015049a015a474c85d07a9222e22e83d490bb478c27c4845876a0ebc1dc83a7242d20ee19b81bc900308541078213152a26d40658a4c8fef16543e3c61b05191f162ea845883730e0c30c81b903fd1f0e037810b002630d405a87c186c649923dbc0770ce61162390d2210e2e4872386c71d24411b7e2ca84fd0aed18de31786350c6e1d241b892f48db304742b486d10a291ad6918826c82af055c0bf46af860e1b6c39946a988fe4c4233ec3650d361e6a329c5a7063e060a327c2bd0231192e2d3817e8c8f1954320c68d0d8d18ae48e879c8b97060c36e853889ff15c420144ab885219aa24bc5d50da61164005851688ef12248e942b5817602d415a811688d3095c17a8238809b013496e4461809a48321dfc04d24cd0ef60268d04877701346f643b7809a492a1d8c04d0b950ea60268cd286a30134487433f809a0ef219ec04d247d0b96026888a85c7013492a428d809a193a0dbc04d077d039e19e83a1067d039617283ab05c5026e67983d2812f1f6410e404d812e01343398e470cae2004728404d9c8e039c02686c9036d01367258e5901ca026c02687791c7d03960268e3f01ce13fc72383b107520cdc3648e59012e0eec1a8828d0ef2196435486b11d4203944228c0e851b0a3404b8e4707620ea419b8e590f8e1f0c1dd80e5052a19643588cdb096a38c2146c6a91c8d06c66468ba6835f062c58940e7809a039c71f41a98442069e65284f881cf039c72341a5a5220a02073ce590f8e1f143e083b107520cdc0738779013613fc39386a90d4e304431540ff90da0b12073c0e71c95039631580e481cf1f143e192d50df502ae95683d2812f0134325931917e64c64055828d14d623a4055828d13ea3a2c07380971b9e4c643e387c5076219942128cb101fe09840d4891b24ca3a6207fc0ab051a1f1c3e28667196208f46108e1c81cf02ac146931913c61b7c055828d01fe35fc03380e70f8e1f140d38495087622ac8d781a4834f025c14680ab1b9e4c6420192750a76324476740ff81ce02ac146801b00323a2c70e8a2711d20f4444b87d910be087c77482c92525039e055828d0dbe013452f801b0d6902ae05580ff00320edc24b80ab035e4c6407386d3012e069a07fc3b7263202ac0d780e701fe308c50a86df009a0eec1d8828518be2a4c0d843b7a63202ac0d780e70da6025c96081a7834e159c6d941af809a192c247801b0915039e05580e70036191c299801918461b7c3e387c3256e4a4c50f81af08ca3a1472e82d318aa19e462b41af8f8a1f0c65c8cb72506312a073c0ab009a1f1c3e283bb0762039c14482250ccd039e0558a73035e039a0d8c7c70f8a316a0d7c04d168200745f740e798461f145fa8a151526025c98c86cf257236ca055c1b1035e02ac611931907861b7c026864107760edc1d883a9002211840378075050a11a4235885d18be280c07385df1ade16f44e640e7a632191c1db856724ea039c0c1816488d34c641e180ab0022118403a84690caa0eec1d8804d00de0a1457b8c23036206bc23b92750ca6039c3b48a3d1bad11de98c80ab07860044230807507760ec4026806f050a308c0d886df0c82177c4e68e3b0b7a375a234c7c30f8219041d883a9141d11860d784612632246c4dc4461a63206bc3258641098249d41d487c30f820ec435741b1a632192c0268bf2815702ac0d7c0971b6502ae3e187c10c820ec41d4811d02361aba04bcc23051a1b7c02687c70f8a1f0c3db86470c820eec1db83b1026602ac23b8c2508c211a438687f7095633bc67f867d181a0a14140801903622ebc103809719d206bc3ed857702fe1c0c39081731005025e05584ab0f8a1f0c0d88baf07760ec40268c2308ee1f1c67f867d181a0a141d4806f012e1b6414a8a251b42032461c41b182661fdc3e187c5015612ac1dd83b1009a308c23b87c719fe19f460682850502006432083a903fe39bc0d88ce88957308c23b80ab263201343e387c507760ec433c867f18120a0494f931902661fdc3e280ab0e1a1f1c23b8c230cf233ac1dd83b1009a19fc604828505021b7c232845d0c8e0edc907872102de34c469f930f09561b641fd8bab00de04dc56c8c7c9007183c1be925c8fef11dc055813318460a3498c8647076e2d549078d4902de1c863e387c50f862a7433c8aa08e1b308c23b8c250e1a) (ReplayFast.packedGroup 6 0x83c03080ef141613c43248643076a085410783a70b5227f403180691af2354c6af8ae90aee0bf46a7854b05de2a32574c20f0422084c0308add823606f4190816302ca0ba429d91d093fb282c107821100c216a46a58da500ca360c2ed8da713fa046c56e81bc93fb363c6d284f10c92190c1da821504220e9c2bb8d8105fa152c17789fc95bb0c846cf87a115ba14ec2a384031b292a6e4008a9b00c2085410780ef078a195450584f117fe352c0348ae91aa52ffe50584f100ca018c6c18ae98bb61b5254dc06108ae11745058215042216a404e8a9a90030f1458a88010ca92a6e7138ae91c912006030845708ba282c2788643042a08442d486cf0bc2200404e8a9b07fe100c202853b09f623048d783d11c4d2eee7418bff1c012a6e505806108ae117432184f10d9e17844008bbb041e084c08d8a9a97e31de44644bbb842a084404e8e2f1b624c4c71348018d9e018410a820f04220ebc1d38bf1066e06f408d80ef177620045fbc0631b152fc60308b5f17762fdc6ba8bf1076a0ebc1dc83a705d20ffc3b88239080a358411e824f0a3a30146ab4bf78c92190c32680631b462fdc17483ff0ee208e42028d91047a093c28e8d87180b0b440554bf780c6368c5f8d2b1192d20065f88d4b1aea20046a74bf5841e084c08d8bf385f6058a400c4f10c92190c10a820f042604cc2a485751002325c143813701862e5a5f8cd6700c636525ddcd5f00c6363a5dac53507bd2dbe10a820f01dd2d7e10a820f15f712d407749fd93fa01fc57e4ac99b32175c6c14a8d96de31ba545c7790a4e0b5c3724a89842a083c10880071519282e5448d8b1416192410a8211075e19341dc80611c72175c6ea80651ab602747138ac915160a042418671016a2d64009843113aa00c2545c215041e084454580bc959301842eb8dd500ca356c10a8211041e0064546c0b5151711040774a89941601a46ea85d71c712a06719806b1b15296664182c494ab19646ca4a35881200c2505ca0b041e08441d783a700c238e450bc11f13c220ea506c2cf058920c61078213023a20c2505ce3300da3752503c7390df528166ad89f780ce38ca4eace2f0812349a4e1ce950cb23b0a4d6c6490c8619346c8851f1b3100c63248215041e0844109800717e2356c00c8031138626b44ea8125024628144fb85390dea1bdc36b8a0b141a0c342c983530bf2281c5dd8a09031607549628832940f085410789d5042626b410889c302ca281c09c8dad1b722fcc11e866a911f183c1be81ee80830d4c3c3403197e2389c6ad80191bfa2b246ad8013003200c402083d3112e203c09782cf1a5501061098211142e28d2018c213041e2b245228211146a2fc46ad8031030e03040008019076a0ebc5fb83d3111e225c3f4880f008204bc151834b043229640578a890bee13540ea8c050209285e1da83af17ed00c6109820f148a084451a80130032001c002821515f62a2c0de8a81031234846e88a170062008c0628a551b52360c5fa816295170014003801900262bec109820f148a084451a8009151606fc546818b1ba2285c0028215041e0ebc0628d83178e03b250bcb5f000604a450b4a8b8426084451a8649176a04a454585330a061954604c76918070ebc1d38336976b0ed41d7821317692d7e0018847042a08448d4822108ba098405e4afb9a5e380457d8b5f0642300c6dc8ca7004621ac00187e7008208f411c82e91cb60b3c1604c038426084451a83b5041e0ebc0b28bbb15162fde0948bb585ba29a25afc213041e29141088a35037a2a040c48dda95f7084c1078a45042228d40df8a8d0316376a564cd5b002600645f88007000a2fdc5648d2f005e05bc6dc8afb16be0b3c72d4b5f8426083c0b182e919be396a57dc0070426083c5648bf11ab6004c697816f1b72058c01a800500322fdc3248643076a08541d7864d1cb60b741678b5f176a030411980ed1b212b2600280071ab600640098ac9006a349a570c7390cd52b265fb83b5041e08441d7821317e62acc5648ae10466058c57d813705ba084457682cf1b692b86108820f15662fdc1da8215075e03b457080c91b1e0b741678aec97ef085410782110426348c0b780351b5a058c5fb8ab3159208cc0768c0315c12fde109820f1a4605bc6d68163006a08540918bf7176a2d7c11980ed1826300e0648d8697ef0ed41d782dc97eb08cc0764899942e22625f9c125024602aa5ddc64917752fc60038005042a083c1088213002e006c68b8bf113862acc51a816f006a353c5648163046603b45fa8ae097e3005c00d8d1717e608f45f84bf3802e006c68b801d000e00141da8215041e0ebc1098bf302de048c6a7816305ba27dc5af8bb5046603b46098bf58192352a5f9c01b003a2fd25f8c01b003a2fc45f98bf5874e0ee41da83af1aae084c16e8d5f059e29a25f9c3b5042a0ebc091803505ba27da5f8c3b5075e084c52a812305ba2ed2577c4e315dd2fbe18b830f04712f96328835d06c21a8a5e4c01904f608c20d6c61303592f1e149833493b301d40f9811b154926d621283fe8dd3199c18c86e905c10a1e4ec813713690a0e14183ad050d2ede15384db0d792ec61e183c509c212ea2bec30d0b2605dc96f81068af315f431e85789337183430589670722266a5d7c0c906f207c25d6c45f08c6221a399c30d0e65)) (q (ReplayFast.packedGroup 6 0x3bac3c3892d125e4a7447387a3176d2d4e32183a70e361ed236dc1a50312083c36d836d06d62d4c1198b7099f7336c3ce46db834a062410a820f13b619341dc86db054e1dfa36dc1a503122ce410a820f13b60d1c6598205073e22d467a8b8b0db6198c5d24cf78f0e2e9a36dc1a50312083c67b8b65196608544ed820516720d1c1cf88b519ea2e2c3308ba3187a24c41d786db0f3a1bdc0928b9e99ef06940918cb28db706941a381891452083c1088cb7174e1f843c386db0cf61b5c5b28c63143533d601b84d919df072c0844b39841e1efc3de8ba30cbe2e923bfc6c7174506966598211075e1dfc59c879d034a2cde37986f115e6049c59541a584221dfc59c8cb3166e0c342c981a499d31c143d241a584222cdc3de83af0f3a1b5c1078abd06de08544e582050c9a0ee439b86c712322cd41538c3d068a0d0c56b81a515e5336e32183a70eb22c543da477f841e084455e836f042a272c659864d0692336c59b830d0b261dfc67487770ede164c18687bb0c8608141d38c3d12321cd438187b48eff08441078a290c860e9c76b8cef0f6222041078211157a183c3dd8215139608146798b35054e136c61e888912321dfc39b4cf38c9a0ee43634cef8f76084410a89cb040a19343818735123230f4674c29f054e2b5c9678b3499b71ddc6598cdb0ede33a2675c6f5165533a65148ed7042208544e5820f19d22cd433c867b14762b5c63b8d47006e00d458b8663159531de10a864d042631dc331842b23de015a63bc215075e0ee4109805f00b2097c63b4ce9842208544e582130cbe1974565805f006a351a66dc643074e1ed41078211157a32cc109871b0e322bfc0b481371b6128a632183a70e8a1ecc5144cd3842a083c4e982a71705332e1078211170a062c58841af841e08440d74cc7841e08441098a330316290a662c1cb104532ee59b8189174932de0c485f9174d32ce10782110426293c0c48a3899631ef4186859324ad28a61d787450f36085410782110c9a22046458c89140232c4659829f054e28a49678c9c9967084458683af0e8a1e6c65085f906a6083c5c0860f06fa084c542821514021ee41028cb3187a24fc8ff8cb7193a1c1464f865d190e13642c88888996f081461e8901042a2edc5004cb3841e2e043078213150a085450087b9040a0c241868bb9193e197c64e84db0cc61af464388ff0b22239a658c20f042222041d787450f36322c644864d07721b1c3538c9c995b04dc1808d3b03e1322e10782110e9a1d240d84c89841e08443a381af835e2e1a597c48100362ef422c8b59067a0f8a458c06d0656170459787a11161320608e800718fb096411c805d0cd60c4c3254c6f973a0a32635c133030a13c40904c6987fe100c202853b17253186290851f2171317e309857498bb058430f81fe98b7160c302863a98ab0454912811698a701a43eb4c4f8a5e0a32626c47f08b1308e0358c229883100426f840298770d7416e4c398d9e19bc3ba489991320fe261ac45909ba116a614c66f0d961e343b943e1802e0f82613c8fb0b3605641d1817e984b1f4440588690262063c1624c23804212848f44c13916610fa608c007000a49da607c3c5023e23742eb8c0d8ca21462602c48108a92ffe5cb843707a92fde33992408fef137436991c30fee145a5ddc52924852e5e28f84f89537159420143e587820f92505c013234127ee27c91f90ea52006354861508b1030e2d48643141613c406185df153628144fd880095d3106c33449fb80360ebc1dc80610422085405980b509120a04321820f0c9a03bc25d864d07721b1c20d8845849e19a2400c215041e084403088450166001c00c81bd0642389c6fe88011c41211603089fd04c209ec4228e2713f637f24fec21504220ebc32683b9091602f44fe828095bb001c05a4a9b81862a02546c2690439030e0618a898cb2390a4fec2150422006405a49d18d921cb20d4c2e925d9030e06181a9019d26b6108821314ae049456641a980c22d7c71740c3818611045058215042201842d4809d017a02d41308019135a2d7c7398e050a3e06a472f49ad842a084404e8a0b09e2030c2208061016a006405e82610b5227444d68d870352363a4e8ce21018611040308211042a02d400c8007017a098404e844d14160ee41d385a9052a27424fdc51f03530b3c0d449d180d20f14107821100c208ec11b823d13a20c840de8dd493a30ba41da820f074e084c8e882c70a7621ac432816523b2211c17e84f9162a147c5dd4801859e147c8ee4287850e018c0348d52850f352c0328d828187030c10a8211075e0ee40308671088e2dbc06780bd016a006414040cf97ee356a061c3c510022a6c14389d113fa018422b845d123a190c50584f10c9215dc2d480c3019e100c4fd82ef0cb6397a4fdc65b1b75033e3218a0b09e2178410a8211013a1924107864d00c2033c60181bd151236446c0854b192127461da83a705f90a1e5058a9b078a13c4321806113a20a1c108820f0bb6300c0de49d182360a1e48e85e0818713c41078211042601845b78da500d237cc7368add0c92190c1da8215041e0e9c109857705fa372406789fb13a2030c143813f134527ee10a820f042603040a2828693a3083c1098a49027e2e5a067c215041e033c4fd80c116d9033e10a820f0186033c4e849fd842a) (q (ReplayFast.packedGroup 6 0x8440538041032a0854107818f137633cc55f84db054e1efc1098a2b1452081436b85b5158617ac1a48787125e239c2c685870b262ae455d8ac10dea1dfc5568881060a18da2dac6d706ea08440538041032a0854107818f137633cc55f84db0f7e084c51582050b6a1bcc37b8ac115720c342c985e7258a221a2dac3af0f360dd410880a70082065410a820f031e26ec6798abf054e1efc1098a2b1452081432683b9074e2ab41a183050b6a220455083710ce60e7c61e88b5127e1e9c3568aab052a02fc411807d091e0a1455a808b143516d6108820f075e1e6c3658955072b1d6432a4375814e01040ca8211041e063c4aa8643074e17f430085b70b6a17fc55d888106ea2ada0d2cab9024e2ab2020c215041e19341dc81a513a6010426d86c71705010632683b90d8e029c66380411996164c102820f0422069455885ed0c560e54440860111ce23fc10a89d317061a9c5db4395814e331c0208ccb041e08440d28ab10bda190c10283a7072a1ed43818cb08e3f4aac6774395814e083c0d285fd0b6e16d42ff8b7f16f6083c4b18643074e0dd63da87b30e3e0dd4339865486eb190c32684bb0aca3ab2020c62b041e0694053821106ea0e5402085fd0c022dfc3bf88808c57083c0d28963145208441d787b90f7634544408cfb170d0e5610781a5014e331c2c6859116fa2ddc1ca865d19a6083c1ba821513a6198c5a18035061204243fe885104890e56107821513a60844558864d00fa022445e8b7886eb083c10a89d3039b136c26c8b830cba2dda020c0a7041e08440d28ab10bda08544e98cc7040a239c31d892f255601045c1865f0cba2d0c5bb82a319e90106053820f0422069455885ed042a274c6638a29075e1adc15380410dae1e740d787e10cf219ec5bc8a1b039a2df41ba837982462d721bac20f042a274c1da83af06ea01f4084803505ce088c5a14375875e19341dc82890926088c1eb8668839b083c108812515610106107821115620ebc0208b870f3a1bc40928b7c834b029c6638211075e062c0d2879d039a332c0f5c6f10de62c240938aea839b0844053818b19e6180c10781cd11021ee41d781a50f3a1b5c3cd8aa10ce6331c18685930e5e085410889c1161e136c102864d0cca1cdc48b88e70bd2179c58291ab1611069610a8211014e062c4e08cf3161e136c153820f039a22043dc81a50c06331c5148205035e1dbc2f58ed70cf619e45678b0503d6332c18685931112239c3c089170e6d07ae10a8211138231dc6a38037006a2c0c3318ac6839b0844053818b0c9a0ee40e686c7161d07360d280a70316190c10883a70f6a1ecc38181eb19960dd42f58b130eb207321bac0a7198e0854108818b1382136c3018205196107ae32183a70f6a0854108818b1382136c15387bf0c06331c1078205075e084c5a9877f15f205a45858137060236fc2c387390f3a371495e81ae839b08444ab83af0bd6179c5898b090dd61e720d2c2150422029c0c589c1198e083c1ca837d03ce078c1bc837511022b7c57c8cf316a62c3c66584db0afa00d41198ac6814f029c32683b9034a1b1c64e41a58426029c54281a5193e164c186862b04222c3410a8a01041e2e0410283af0c6a32343cd879d03d607340e741eb930a083c5c0821106fa336c44041cf83d6136c15381cf111107ae15381ea8c6b0a9c18683530c6a07ae0f581e9073e22d4662463586a617e426d82a70b260c34444863b03ce4aac66241a58c56029c1098a8504222c3410a8a01041e2e045148649076a08141d78cff034a0c24180830517723194623865f16a6327444084db0c1e18d43ce87430cc632343818c870bf21644401463584262a141088b0d041e2e0410286d70dea1bcc64c8c8d0be61634549462b814e26141078b81145208441d787b90f7634544408c8d0eb218aa0d2c0a71a1a33fc0d28213150a084458682151402083c5c08a29040a0ebc1dc839f248e21bc45a8ba5252a21446438d05177200d40928c990c6a1e74646865d0bf21f841238c9d042e136c33d810917d201f41444d05814e343467f81a51a0934361078b8104220df41ba888116a6319267fc211014e2c341078b81075e0d2c1a98c4719fe3232682c213150a08445868215140208141cf8ba50cc6321a5d2c8b519e918d636b86f1191a17e43c341a5842a280415182a71772197c64e40a7945208541078205042232cc0d28189068e276c05386290c6a18bc2c685870b22164c5cf8ba117162e9436d877f1102215c67b8c3d05460a9c5a28661174533de10783090cc62d1242bc649076a083c49f89310f4a1c0c3a186d70de233da3bfc643074e1c643da46db841e08441b5837116e22d4c44040a7841e06940c4821513b60d1c65983b5040a08441d786db168a00d415183090efe22046798ba30f7e136c59c836b16e22d4c5d281cb0212048c3fe8b65246a214439b80a70dae215a59cc309054600d41cf88b519dd1dfe6598309042a083c0c489db054600d41a382050c9a0ee43dc8371073e072c45a810909b61dfa36dc20f034a062410a89db196628a41028211075e2ce436d839306020c341828b71174a2d9432f8ba309b62d4c44087a30e061c745d086070f4a24f44738cb719ff1bcc3ce47a3841e08440c48b53110208544ed84db068e19241028837244232dc5d3876f0dae) (ReplayFast.packedGroup 6 0x48c447b86be8c6b083c10a89db04221a5434b8b91017a02246ad45b7842a083c1ba81cf0312276c02082110f7e1eec59a8ba70d2a1a5c5c880bd0112342210dc215041e0dd40e7818913b601043218211074e0a7c1538a1b166a1a3434b821b0f661ed4252c6cf0ee5086e10a820f06ea073c0c489db054e2cd40208211053e286c34b81b10ede16d472a41d1841e0dd40e78189068e32cc1028211075e0744314862f0b0e16342c9859117422e7c5578b8b0efe33dc4408c3d10ae1d1464586f10f3107461078375039e062465980410cee08440e88301061a0c145b88aaf16ca2d4c44081d3036232dc3b78c8b0fc224bc49289330436181c5d0871d14121e8c59a421b842a083c1ba81cf0312276c10288e709b61e9459a87031411074e0208649075e20dc3798c390f31074610a820f06ea073c0c489db068e32cc0208677040a08443e49247073e4a745d281d11672074c10d8889196e17dc51d8695170e2cd210dc375039e06241078b451716010433b821b0d76198459a421b817e083c1ba81cf031225a40208643042219341d384a517321304261867107f62e8430388810f661ed436788510ee5074e10281cf068e491c0e88c3d12621f243ef8215041e0dd40c489db008219dc3218211074e074c0828627010e022450d8a3b0d3606c43c487450b6d074610a820f06ea073c0c489db068e010433b821109aa136c51d8b350d32286c04386b4839f0dd40208215041e0814108821317022a1450081d10dda18d43908aaf0f7a164c10d8c290d4e22041be81cf11e632720e9c7c911121f7c0e9810497131ecc3da8aab8d9e48724c2c5f90f1523ce3de867711e61cdc65089190d2e30f414f8be88e4318d437681d1042a28041098a8506ea010433b82051a1a1c846878b87193a197c32e8bb900be00d46a0472186ea343431a86ed03a208545008213150a083c5c080410cee08141088c290d4e22043dc8721193a0a9c0e78c3d0c5e16344988c990f161bc46504721841e08441ba804118521a9c5c488808c6b084c542830d060a2abc62386350dea049464c463584262a141868aaf06022aac1848bb9073626140208649075e197c3908c9d0f3218d40d84ba98da61952376c6d7043518d62fc87bb03a208545008213150a083c5c08375008219dc10282110c6a136c5578d0d18e223fc480929d116a30f45d4830117722aac3318b53190e22042c8860f11b5086e1098a850436048c623421b876a0ebc17041d186ea083c5c08187042a28041098a8500820e641a781d106960d4c5f48c4719421a5c64e86ed006a086c5dc86d718c51bb610a8a0109b6010433b8109116a32f210dcbe900821a4462382151402084c5428985006a00bc5dc87d30446213410d86550dda384a5d1c78b09aa07d25c3c2a709b6302a5bfc211042a272c586837500820a7c1538ad70d2e2cd2481c695191107ae26d890318e106961ba81a5198e010461486d70cee083c10886a7110207ac107821115620df430182151382331c10981af191217ac3c18925125a24cc94e87a50e0631c4587865f0cba2e1c56341a5808230a436b83750cee085410782110426063c0ca89bb14561a9c440874d0c020dc40d28ac306921e14492892d12664a743d2870318e22afc32f865d170e2a9a0d2c20f0426084451586f10de6069259bc20f04220dd40208c290d4e22046598b3719152cd61078211166a06245d14a09841e08441ba8643074e1ec44408cb3042a084c32f865d00be31945bf803500762822632c20f04222b2c0c48b4497131ce45c44ba9806a0c2408481d118792e2610a8a0104262a1432f865d17722e1e02f803516ff351c6a287a11a792abe1ba8aaf193d2dee151803506121f24429824683630dd4107821103612d9e32483b5075e049409182e10a6a310a589d1c9100a000a57cc18915e52abe107821119752aae1ba820f042231945b3818b15f11f5616887d509ed2a861078213000e0592549c07308b128a6020866f0ee61dd4428c66f19a1208e01391e890070854107800d01dd1e1e3388073090611623c0c3c50ca91bde32683c50782122a357c215042610ac02c4031886200c2353c643074e1eca33dc7390cc918de39c86668c570c342c992588b6f1ecc2dac5b50e961d245d445b597122e021bac20f042207046ea40a780de2dba020c20f042207046ea83750422029c0208195042a083c0c789bb19e62afc26d82a70f7e25541098a2b145219241da83af0c9a16d43ce8ac30bd60d242db88810ede0dc476b8ee10cf21aac55a8ab70c5616342c385910b262ae455d8ab315820f5c3a187152426122a315c20f042608445158649040a218c444893306020c343d28aaf15821c0c91045b78422029c0208195041e063c2db8aad075e1e7456183490bd60dd410a89bb19e62afc26d82a70f7e084c5158a290c86081432683b9074e1ed43d9862b0d9e1dcc44288db0ce64a543ef87890cf219ec55a8a1b091e0a0403e8223021200d455345b78082083c0538195031e08441d7879d15860d242f58375042a26ec6798abf09b60a9c3df82131456190c10283a7060a16dc3da87030c56221c444923506d61abc5578b53158118ae108820f042628ac2c3859315761dfc56045b7814e01040ca820f0422063c1d7879d19e62afc51488810ede1a9c77045b586ea)))) (q (q (ReplayFast.packedGroup 6 0x7340d28109010e022450d8b790d361a4c32a81af0e261c5c38a86cf0b6a2ff40b48dcc834b083c10a89d30c9207341098a43006a0a8c3fe88b5114623fc09286bf16fa2e0c32e8b770b221f72082c10106ea010433b8215042207440d281b1020a07c466389c103ce086c26d84d9161e1974581421b842a08444e08ac7006a0a8c10d810683cf085410889c1158e00d41518309041e2ac41da8677040a0ebc05f81e10196079c583826d161e1efc6388b8712020a84123821705aa0b9c575426d8c86085432682130cba017c2618d1f048b15c4200421b842a08444e08ac7006a0a8c1078ab10c06192410282130ffa22d495588a311fe1afc587865d00be2c0c6838591082a18ec1e485e70a722c220f8c3b5020206941ba8215041e08441d78213032a26ec5158aa706120a8c01a81f1157e197402f8ab31a7a350410d8855048e085c16b82e71559086e1088215041e26ec26c821314561644321864d116a21f40838413017e0fa425184c3156d07c6107821304220dd40808195145608544dd803505460c24020867718e224041508244820b0dd408081d1008219dc082866303e2085410782050422331c4e08ab1161e2c0c0c986030f7e0a9c26d8c710b2200dc47f88b510fa239c08384150bd2179c062920283e304041ba80410cee085410782050422084c0cb8195137628ac55f8ab30f7e0a9c26d8c710b2200dc47f929d116a21f40838413082a00a43eb889703e2236c2f4923683e304041ba820f042218042fe88810efe2aea0e8c20f0422332c0ca8ac08363040432483b5034a1d0a082c211020a197c588410582020dd41078211032a197c560410186ea08541088101161a272c08282a3054e2b2c59a826d020204141ba8211161a08544e582a7166a07c41518acb05322b9c1cd820f157a084c51c8593036205dc09b823315fd06c6080810516fe06c4108821513960a7c56b804106ea2c341538b350d322c7c2fa83990cee207c94a81d10f1107a60f081e90ffe05da0f8c211042a272c1518acb042628e401b8661162d041610782110202041405f8abd042a272c0648ae703a70ee41d38294820b04141088101161a0dd41078abd06de084c51c8205075e074c3a283250f321b5c35388810f722cdc5578593061a4b1443741d3842204045868375041e2af40c88213147208544e581d3006a00bc56587d3109a07c41a2834315ae087457982231bf907c61098211020228e408282151396074c01a8acb006e2c5c3318aaf061a1ef4586820f157a0dbc4ae8041040a0e7c4378843246a086c3378cd1008208440808b0d041e2af41b7821314720dd41da8205074e220461c860f03e232b409983048437084c108810114722b2c58b8663155e0c342c983af0f321b5c39b41d3820a086c1088101161a083c55e836f042a272c0208649076a081408388b503a60ca45578743060220dc6148af31a2a0d0c1cf43298422085408089cb0436083c55e821314720ed41d3857d026604dc182c2fd15fd074e10882150202272c10d81070ff224cc45a8b0d041e2af41b7821314720dd438181d3155e15f409b813903ca2bfc59887a50e4622020e9c10504220404586820f157a0dbc4ae8041040a0c04182839f068a0d0c56b8af30d22074c3898654860b0844080895d06ea010410787b91a2a21444404301842608440808a3906020c1457f8af316a6074a082c21b042204045868375041e2af40c8836f042a272c0d883290c4e17d42f88a3b1656074408288810ede0db425481070ff20e4c4998b508953084c1088a39042a272c01b802f162e46a424fc3d71d110e4e0e8821102022c340d883490f76083c55e836f042628e402086770c920ed410287fb116a4a541cf8785061a1b5c3a18aae86db04143b7820f04220dd419481d1020206c42f88b2b0bea28ec55e82151396010432486430c9a02fc0f080cb1b9a2c9c26184c1106211fc2994105842204044ae8643074e04145938a3d0f661b3c5144105842204040d883290be22cac10783750bea28ec3138b0d06921eec10d8abd06de084c51c8215139608140658cad15fe2d4c557830d0f921f7c45f8107020a00b401b807d162e319c636843307d212a2194c1b1065207463a28643074e083c1088375036204040e88b0c865308440808b0d06921eec10d820f157a0dbc1098a3906ea010433b8649076a08143c48925125e24c44998c3d06020c341828aff155e2bcc5a988810c1e1e9447387030b1a33ac3a1421b84220404586820f157a0dbc1098a39042a272c1ba80410cee081431c863109aa136c51d8b350d321a540d88adb04361e244988c3d06120c34565826d8cbe2aba10dc3750c86083c10883a70e8a07463a481cf8f662202080c375008219dc10a820f039e32cc0c489db043616dc0e8839306520db436d8aaf0b2609b40d88cb70fc224ac496893110421f7c24f871f02ee072c26780d90201127e1ba81cf0312083c10a89db1966086c2db81d1008219dc194826d196e06c43f0892f174a2e2c496929d006a2d143308c71166909b61ba81cf1966062410d85b703a21b6c5578593041e084410a89db068e010433b8643040a193431a8b3509b609b450d869b172202242fb868d11fe22d445c88e7020a11cc24f80bf086613045cc468d842a083c4ed84db0d7d09b626d808704da) (q (ReplayFast.packedGroup 6 0x4c493781c904c202ea2f3c8c709f1172e1068b7a8b73082c31545b78562191a2dac5a10b9516be2fb8a22877701c41dd41a585fe06922d6c20b196115f60398b2e8953132c62d4113822608545a044a5882e283a1abca9f08ad073626e81cc82030d5c080449f88fe200205cc0130171125e2648926806b164c01a439b8ce231321ccc60513350e4e2148bba86fb01dc57d437b823a31ea1bcc0731809055e189815686eb184c36f436d855619021a1c6730f890ca63398496864b0f1c46e43058bf21f82180c38918b90b9e03b8b5e854318845d8426d91fa2ca2123c5990e19086e277864e83e30c7c32540558b4a01520f5c31b02fd07a61b2879a83a30b6c11541cf859e087a0e6c4df07c506c617d823a835f006413d822c834b0dec2c3813f0e1e05dc17892e71039041630b87b282031da419b40418f3a48743cc4035861a1cd2017c643041e08441d3804106ea00d4440802f0f661ed433784a4805f083c1088375006a2204080802f032a063c020895510a21a9a01ac10506ea0404017818f041e084c108819514560c342c9821513761ef40208677040a1d343008371006a2b0c2f583490f1224bc49888e7187a135426d829f156a2afc34c8a1a806b00bc1b88101020a0dd40c7820f042608440ca8a2b061a08544dd87bd008219dc10280350bd22ad434a869b157e286c1a28b86806b01041ba8101005e063c0ca803506e218043a68105041e084c1088a2b0b261ef41028863126633a201ac211042a083c4dd84d509b62ad434a8abe805f04143de810106ea010433b8215041e08141088cc70b26069436b8c29005e062c2f689d30d4e22043008035006e13640f381b111ce0e6414f892f0f16286c34b81ae806b0404107821106ea01040d28c29005e062c35388810c0208544e985ed0dae041466385930f7a081401a84d511ce245c0f4403582020dd4017818b041e084402081a51852258c35388810c0217b40828cc70b261ef433b8b79006a06c4345812316ba049432a86ef16f906c6107821513a608145c18cd309b6074201ac20f16ee08544e985930f7a00d40d88b42805f01040d28c2906ea04046638215041e08444e08ab10326073401b802f1606073c2f485e70b5e2c148d4849f1611073e0808375041e084455882151382331c02081a518521a9c440837d0c061b5c082830d0b261ef410281cf03d6245c48c88e7187a135426d8b05161e1a6434a8ada83d7164c0f4c7050e65073e108821513820dd40808cc7039a00dc5818035158e0a9c3308b0e839b083c10883750082069461486a7110204045588603042a270436b8105198e0c342c987bd0cee08140e781eb161e07341cc829f159e1a6434b8b05174606ba0e6c211040a331c10a89c1041e2ac430181eb161e0df40f484d5039a240c58241eb854e136c0f441cf86ea01040d28c29020216bc72a41a5842204041ba81a50316064c6638041075e07ac2f585e90bce16b40d78b0516121e64347821b00820dd408081a50316084410a89c1039e2c3c33b81f1017e03240e98ade843708445828957042a270401b802f160646a432a83d70da639ea0f8c2150422270426d82a7020e22d495041eb842a08440808375034a062c4e081cf161e180c0828cc70b261ef40208677040a07aa0e7c21102020dd40d2818b0c06041466385930f7a0104321820f040a0e9c10d81f1158e09b431d88e7255624bc1738acf048e2c1434a82a1039e06ba173c21b042219dc1da83af0d2e06bc46b89ff15d5091e10a821113820a7c0458109006e091a150c21b0cee084434c869515b61e240d7426d82020dd40d2818b042207c4563821513821364123c661160507c602083750202062c10d8215042227043018105198e0c342c987bd0c86083c10283a703e213545828695035e091c0e7c7450e8e073a123c18b042208544e08205198e180c10d81f109aa2c1434a81af0d322b6c01a82a30cee07343c481e3125620840bb421b842217ac2f481af0d2a2c120f8c035054607a60f4863b2556041a0e6c2150422270433b82050c62135458286990d2a2b6c0d78c3d12621e220d2c3750202331c0208649042a083c10889d315620694440821b03e2135426d8b7917061a6434a8a1b0ede021c6be8125091214e45be41a5841e06945a1821513a6041408083750082190c1d381cd09aa136c5bc8b830f6a1ecc345869509490736663820f042a274c01a82a304222ac42f689630b261ef433b8205075e1c7c498863b0b721f840d788510f3106961078963042a274c1ba804104220734669829f14361a645bc84d5034a086a0e6c101041e084455885ed042a274c0828375198e164c3de80410cee08140e688810c02079c0d88b7684370dd4080820f042222040f88601156217b40828cc70b261ef40208677040a0ebc473892f0fc206bc3cc866f0eea1b4c5b341f1875e1d143cc8c888363083c10a89d3040a19840d841e7806e13640e8c71f0c7507361078963034a01020d8c1eb1705069632183a7171104160808375008219dc10a820f042604140c5818f13a6290c5c281a50cc6197c5bb8b8319a631c45d288fe834b04041ba81050316083c0c78b850426290c5a181a5024a2df437a8378834b0dd40808105031e084c107818b148608544e9803505462e144b180410cee19241da82110e86) (ReplayFast.packedGroup 6 0x1a4003800b016d034e2338914816f02dc05d80f70392034c21a819a9a13047c82f4d078fb221b43c54d058a4e33ea67fc11f20d533ee0b7812e99ef195c8c34cf58fa61da2679c06d21c933be036911699d7202c09742c18582073a54fc06d153d33a625c84b10519336e2b58cd58972100a669c5db0f0d322e2328c8a99a30ba464d4147828e0b0a5ffc89523b22ffa666caaf1661332e036906895872b0c1ea4cc783ae02ea65ec5bd197933162de806d0fae32f646588b3144f241429d8a269977009c3eb8cb78a3e2ab2659c5db08b132c60328f6a89eb13d421c4cafa1ca32b603592a8994b008c77b4ca188de018c9014c9f801618aa646c4651919173e64485cf13fd19b633686a697f3009c5fc4c9d833e05141634c999052067a646c77516ae22ac20291b8991701ac971495d99220f5444b880f10da2572644c45b150a11623fbc7f71e3518ae173862a955b232c44b8aac955f147c5574c87993631ee74885ae98ef195c82d4c71801622548ec860e98cb06140904c63804e314a253cd39094d3176195910e98b71ca4626c38b14bd311e2108c458ab2100261fc269012130f62ac899a8c572d6425a862a987301b42de91b28eeb01b43ba4c318a4213e2615c52724052e562328b94984b40a408d907498274aac31d4c0b9816047c08e8ff69817415408d9008980b42d408e900497fb0b4c51142c199e20b02551c1df15452eee864811d200d2ee6104820b02550fd61fa8904970b2e1408f811d1ff52ec688e811f20d12e9e869811d20152e96407886d174704c40c682c497432e445cfd1d916612e668ec8768972b01b42de920b172314746184915922a47225c7c65920b12e2e2938720971314741f84b87912e22cc232843b07da0f425c2d041023642225c1c2692349021616b8527026202141ea4b818fae1c325bfc51d16912c4e03282d716252df6237920296f7404c08d905e96f311bc032920296ef01943eb43f7900a21921f8c3f707e22e4a5b8d1c505892d9e2908b4896cb0b443b44b6380ca1f4a5afc8970c1f183c5cb4b5d8a3e1c2e3858b3096b7147c3864b53833e2d46415886a968b1f841ea4b438fa62cc25a0cb3121392ce62ed845a966f1f2c5984b35859e46923e5c0290f952cc61678768965f0b5c8d24b299a9a219a593c10b00ad2c7e0148c52962f232c5cb4b1184b22c12587d079023640aa586c65921411c8e28e8722960f016402b8405047a308215ac8c323a2204c0c8c191029d06ae003800b1526115c0d584e3022e0ad41d6925a960b0bec11c41ab800e002c0d589ca96070b4c0974aff801611040d980ee8357001c0058a93035602d2491c86d12452bee3eb8af9984a2bde46584f895e7329442f4aeb88122732573c02b0a921bba56fc4090a3a1cca56dc40915af147c399c73307a502e608580070171179e2de806d0bcd07ae03685bd0dda304a05cc0b903d6016a567c2d70a4e04bc48ac91507a92b2e5608056958f19648b745eb800e002c16b85ea83ff0e340ff48c78056231c5a44ac3a56a2242560c17b02fe169402d4abf8b2a14ca55dc6150bc52ace0368fa48cdb26d412c82370472091c3364aaf912a4764556d29b07a52a9e2b3840093ff01cc4ff828d095a115a54fc46519292a7608784c0950b12cc4ff4a6f8166335405d4a65800e109402e4a5586ba0a0251ec211042a02ca424c02b0fa51a1e110868711c2212251dc1a7043d28a68e784f6944f32bc6174a23a49e0b1250dc4092351283e32b8fc2911b0e941d98253111928261c78726940319647e1437f86fe06da4ffc47d0519276e2598b94862308ec188823693a7096411c49cb816a1f0405b496386fe258a4e0c9c113962ab40c78b649397065457c49c195d6311c0c58b5c9337108c20047638ec60d6c3cc47c788b630d43e3496985e6289c11c4963870208ea4aec2c3027e04ba4aac63d0a7124c63228538925f095411c492d987e2d6c09c8a64924f31145ae813914cd24664808b63026e29ba481c31302fd24060a2813f14810d8e05a8363016d23de536813916c123ce0be8a6c903f0e34101466d87f6207c33648dd855e045a46bc2d7059e3f3a336c3fb1d2e19b245fc55508421002440cfef0cae3fd211ac2e9046921f613080b690df0b3c3904857843e30ac425485594aa367a428c38f0f65207e158866c903b145c28c88018b2a14e213ec1bd0bc509d613e8275036d1ffe32c8fea8ffb196432d8ff08ff31e7c39347f782f605bc53647e1912e1f763ec886d0e8d1f562de87c596ae13e42028b8e8e4349a423288970e424aba3d1c25925f91e2e16887468f0b05bc16b812e8e4321b4390477f999a1b923bac5bd08791da6426886b0e8f1c8410f47339126475c5a4472385a213dc3ea88c1108e46bc110867f07a91c2e44a91d90e151c8611e92ef05851c7e32c8fee8e2f096402e460f8c1e0f52386c8cb112e1c2e27b83ef07a51c163928af70e511bd6210855b08011bbe37688cb12091bb603687d68dbf16f461746db8e161b8a35dc49513691ad62ea83430fee116a353c42508011a6e2de806d23791a4697b83d28d1b107c146468ba49e46fa330c73d0cd9193e29d82e90e5e1ca2325c5e1005d191e1688641865616fc8ee463988ae116c22e85a911d1183e2d4860e8c6b115c315ca9d08b5183e22e84588bd7))) (q (ReplayFast.packedGroup 6 0x3e3405980df14c1219e27882cf048a44cc898832b05de4864433886b1902204c4068f33004605bc653812b030e05223f5c19f09ea05741678677001e1f7444b8267222a195c88c85650da2100432a84050cea0f4c2938d4c84cf225c4598d2e833f05740c2812100aa067c453415d84ce342427a82cf02ba1fac3ee811f112e23bc39dc00f0aca1b4420184010caa101422692e907a505760ae811f20be057427a82cf0fba225c39d811f11df41bc32b906a8e77047c00785650da2100c2008c410caa10141e983d10a36149c2328511210e378c30a85e30da21cea133c26721ce1fae13387eb114f447c43cc65722451fae27a82cf0fba242433b815d04ce003c5aa8e39224a1a34545821922411a361ff84030b2e15ac3464711961e195c6e7426782ba067c6348cb70a3e099c875865721de003c5aa87d9101e12d427a86771f6e38840138ca1188e08647be8a850bd643b2133c19f16f505760ae826721cd1a1632b915884cf0574888815d04cd16ae0038b2684cf119427a82cf0cee1f7439088970a4e447c1e891210cae10146ed912282bb057413342199bb22c520aec19f0e2202fc87284f5196e147c33b800708ca05746488bff079a16ac29d88ef0002019c200840504320b566988f268433203c3f5816f144a04bc096803f04320b5460b86848e231c447e58027195d1c466458fb684cf35245bd84f5059e147c1f48cb7101e1f64436812f04420b0c1628dbb04ce0dac2328de902ba0cbc64885fd10f21c442c388a70aa5067e66684f48287050c0cf4df38cae447a6f8c4b508052eee034802703c22eec3e84ded87a6318c44b4de98b7605726edcdd707fd3266034802703c232643e844398ca21ce491d87590df50576232815d092a10e445588af235e475c1e8929909f505761ff8403080a14ec0ae83d09bb319446eb873907f6316e62d87249baf1ce433d866b05763a5a6e9d3090ccd373e83d811b205935fe2ed854b08b211746484bbb902e053a27acbbb09ea373c63484ad096642846fe86571afe42926e7cd4f09e9372617487f89b8b001c6e1cb2103a7074c94b4dbf8c7e13942f084549a9f001c5909297074e0ee4173829489eb353c27a4dbba032046c8324db99a822c826d9c24f045d34f647e8a729587147c69e44f5a14213d45dd851f21362b0c6d6d04d023640026d5d0110236417227acbbb09e20f2428f8dab08ca33244488893109e475c27a85bb1252152c85290a70d9e311c84a895d05920b4c6bd90a29b572eec28f84f10cee001c1e490ad196e203c32b90cf1a62311c78e816f025e0b2416990cd1b431b246bd4d9f8d92360a6c9d06b0236407a634c51f18d13646817811b20f9363628f8ca09b071ce437e4d7f988e0a326bdc7391add35c60b782c9025d359665b886d19ad35862028a249abf1b2439c872497ff2ffc1e64d3d85a62572698c42504b208dc334805b09de4c22687c25f084a34f45324c0b8b8210f25f1d0d51d862c825ddcbbb1abe09125ddcbbb1abe2f8c33b8007181635c400381850242195c6878d7a9817302c80481851a1e35825ddcbe30cee001c5dd8d651a6235c66b8811b19fd34c60038d311afb195c6bdcecb16412eee6af8be318162eec6988d609aef206c44b4d5f9aee357a6bcce39164135de09986771ae7001c67f4d719bd22c826b7c5330df9359e20f86c69acb3ab45904d618cae43626afcbe3213935762128c7c9a7b07c43354cff849e2c8411c822f045a29ac1d3864d076a0b84967863705f929ce5398c1f049a27bc11c822f05560e1c5f781b697c7047c5f1906b000e04745f18cff1abe403267fccff17c6001c08e8d3d25f6428269ec00f0da2159432a84010806101425a844d0a22146c1e9889718c63f0a67fcbe319fe2f8c69e8d611ab9143628686549ac304740038d5f9b862c826aecd3d17c604748064d3d97c6357433b800725d6357c232806d192a008c69e8b209abf3acc5904d5d97c64282697c46500da47d2675c65721dd2f8e6758d2f1aae001c0078ba9023e039c5f1850f1ab92f8e0078ba90caa2f8c003811f01ce35760178b21a52e093c1178b210459355e32b90a4952b0b4c54a4be3889a2f8a697c00f1752047c36885650caa10042018c4101ce12cc226802f0a2216741464ceb9a9e34bc6a78cea9aa7067c0a082c69aa32fbc0264d4f8cee09c6003800b0792093c1384d4da23238cc88b8c470aca1ce462087250f560a32626c7290e4a31342014ceb8cae426c08e811f08ca01b464a8ceb1a62008c7918c81884a320254fc023153d28960118a249a93419c08d901a84e308bc1168a6b047208dc5f782ab050a0e1c4fe82709a87128493e4d0f9a36343a2e7c6730b9d34fe0108c529a1f343c27f4d3b9a62456202ac0550362346c27f86231b2534c62328d309a730cac8534ba98ce62ea239dc73b076134c60c2806d1b5615c42b281209a5f047c8264ceb824233ac807473b8a561cec288875f0df1347e16990c2958716f403684651585346e27f805501d606c268ac38f14bd344e689811b023a422a689cffd023e410a3eac51f0fa9343e68781b0848b407c08e911e80ab0bec2b880550489344619082c69a1f0bec2b882450966364c02ac23900aa05a2686c35505c133ae2b28daa922b121c14640d385ae149c069419b82de33ac7cf40b788ba) (q (ReplayFast.packedGroup 6 0x1b1a307c85d24d10fc61f88afa85971964899424384860b2c89944738a3e0b3c1668ba515f50b2e32c82ca86ef0fc42f342f18cb24582166c8971196002c30742cb8486055488742a99c422c82121c243178e0a3e32c90ea8487299c5e38c6b065616fc28f8b970c82230c46288c111960b2c1668827123e46bc4368b1f23c21d541638377065616fc4fd87bb0cb60f4c1ea82f10cb20fc420484070bea21d443992e710e2179c45a88b910a6218449c810308e6090c14791ff0cfe19e431682a910fd31a6852912b17923e3261ec6711629309636487390df12ffe8618e9f16412f8e0aa90e2978f147c0aa800721c6299c3209099059236ca5bdd1450cae4522537c32b23c1295633886c68e9f443432b910882ab13c40aa47118f421d3a0d5cd4f21410556388821902aa43940ae90e90ce2327c7db802702ba43a43388c9f1f6e38846348cb7195e1f5c0318f7d090606ac61e88a694870ae408b48198c3a1eba0aac7110432206410c851f20be38840ae90e90e220f240038cb7101e1f644538c4708d20554590806b00ce42547db8f7d19b624545ff85eb1b4243b2513c6c914850556513864b0a3e32dc0aa8a550fae008c7a24a2782ba001c65b87d7004634c479e481980da2d5c40c84251e4d20662de802324f61bb442788cb144d1f5632b90228e230864388818502421cec453471184321f54612821918d21c4439d8c471b6a32ba3eac2190faa2dea122c06b0fa508660ae8219178e2f8c167800700162cc4406881902aa09140998121111a06148918bb11c723cbc68482ef02de329c64d812b029a09840e480830a763e142018401017629bc25c84211229091610c8bc72246195c1224155800e05546ae49ad935a2f525f1cbc70432001c5f1865721b2001c6be4a29994e21aa3dac3910f69222e44586a2902f152c28e8a291b8d06562a582ef0fa249e440b8869029e065490c4dc38cae449a6ddd24f24312f1e5e382191b75055612c81550d4d36ee6668db7a14a195c8504d078a3a341c5564da9a45a478231cc51f0c7135e63c686fe9a9f001c7218b209a9b018c7b84d4988ba36da5e3cd4f178d343e80e811b20d1331e011816f029932fe4588cbf1831299668786a704be05560aa8a64978f08645a0811b000e2c8494b8dc3075e190c5e38bf18bbe00ba5a0c00725f52a1e127822c900f0bf497644ff9b622a1a10ccbf11682201c27f81330792003c00382190ce22c5429b80e5188e3574663817d1a6e382c763816f059e339e2938a6c8d1b0b3c3ee421989fe201c5a08bf1001e2d54099815d000e3afc86982cf166220346ae868d1eb608640b7918f0a4e04ba5f8c807000e13fc5f88671193e370a5a0cccd0a3e201c27f81330792003c0038b410ce22c5429b8ce701ca311c6ae8cc71a46384c16988f299cf19c464f8dc496833334007880716aa13fc0ae8bf119ce353478f4807900e44446bc8d49100e13fc09980071aba11a45a0806b00ce42741678b31101a311c0998121079238e47df8f2f1f0a336c0b7891517fe04bc2938da122412d0627f8807000e04cc6ae8d090fa635245a04d7982ba201c27f8133024206145d84d49900e001c6bc4d2f859e0b0c4368cb6900f34bc4038d489ac347645cb4d4989fe04cc0038ccd1aba3c5c6238ccd0a3e13fc1e4816f1a9214dc07288f305a6428a6a6cc470a3e13fc0ae83c902de352429b80e511e60b3c16990dc91e704cc016816f11e53526623851f07921b2439c8d7b189a0b2429d812f121f243c27b480789fe201c0038d3d1a4e2c82403c51f000e05bc6d982c9025e201c40688050fd221ac46082c309ee0ba429d8239080208f46b04d3b87ee0b0a697cd2f0c960574666909e9a5f192c1384d0980463cba67fc5bd1c321dd2673c0071a613276011927b0fa249e441388691939331e0058caf07fe100c22b856b06a1330628e8aac995f12b4259828c9917119c1e64c658fae3192640c2390e72091a632d27911663302628c53b18a12ffe003800b1876331c16e4bf1826635ca27fc73b09fe406a593c8cd0aa5191e28e864694cf0b3c28f864089ff333427f4a438e723132325c00f155513fe39d8c6509fd0ce61d383af0672192a27fca4309fe299c64f80071b86400254fc5bb18452a166e68a8489ff057427f86711486299e5338a87800e2c848004a85800e2c848084a67874e0ebc108820f0c8636a419b85dd03812986169864094ab31a42dd84951ce9290e00786cf0caa19bc0ae84ff0e77046c02a44ff800e33fc80542d5896a13fa0c3c23d039d057616a8a43030e057452a88a70aca1cec2018897096a318c7db4a559486061c08e9012948705740c2812100aa0b540c38677000e1a146348cb7096a290c32b8fd11a6201a46738f429487061c0ae8677000e3f3403487d71a62008479f46858d0a4552453cceb21d51fae16b8bf085ab061c87287eb023a061c0ae8677000e404c54f82d48fd7061c0ae81850fd6015445389dba29e195c8a848a7830e05746468d3b0cae4552433c61d0f651fae632815c89eb0cac0cfd219004e01a492741878fd6067c27a82cf0fba225c39d815d030a003c5d480e70cee085c08e80070016219c32b902322720cac64088bf111a0b1479b89db02fa21ac0b78ca70f5e299c406812b150e061c034806514aa07243598a431f8e) (ReplayFast.packedGroup 6 0x2dda0aac1552266055488a851f078a0cac5d588cb10da0b1c1748239049e42842a28647225d151639c885d1629055628f815487e31b246c18c2505921ddc16289230ea506e61e292d282ab06e40aa83f1223505560dc911b09ee23048d783d3080a06e41e28155049e26e48878c81080106e609984f1079216fc1958bab0c8227ec46288cb05921ddc48f886d0eaa0b1c3cf82e9010a14dc2a2853b027e051439581f1152e2a0c0dc8a4a8a8b190416485bf065627ec3bb808505a6299c3158545219918ae1e281550a8b093c1664473a18e09b47a943f18a76443c2018aad096a318c7e442cda5de2dd20aac13309e205543288671059a0aec2028b9285771ce433d8dd70cd60aec1ff86c70c7e19142ba8704859b19c41668d39214e16fc4fd909f0ef2428a166c67109ee232c5c98c63080a0b341f883ff096a3f221f8d1810e4645ea166c6471f8a442c25a83fe82ab2c5427b88c5123e055469c90a70b7e1d5484c86b10d661fd47d4827180ee18aa0aac4f7119624a4631845d02aa3f245ac910e82ab191c8858b591f8904f61958d52810b1b245034033827a00cc49c808482431e34914408582aa00cc09e81aa80670484042803304e20b321bbc547172509c632d865904e10b360aa8033010a19cc007922316f509c6339800f2446457a090c0330a3e0554871837721c900ce1668033010a0484337827082db196c88c4121800e003c04284f1030a04840b68032859b0214339803309e20614090800f000e05b6590824f233a0ebc117891d05c100ce0b682cd0066147c1bb909a859b003c0428673244605b4019865b214905b60198155213100ce0b682cf0066055488185bd031b2e645cb416d859e147c5ad880f10da04c4162818d07e100ce167851f010a19cc6388473059a2134435880f039e0b14098812f031e00cc5cb88c1235e0f541e9840502d9101e8bc865722e905ce3bb82610d4504f609e828f02e604f4099865b0a3e2b6c5ad8b49118246bc1e984050d1a101a21bc67319650ad63398b3882e70214007813d0a9219645aa864b0a3e32445a491d9224e11945988872827b0554871813d02e604cc0aa88b482e704f445c8155001e0214367864b02e6195428f800709e20f2415a867f08ca25720b9c271217d04f6598851f059e257445c8c6b02aa203444a91d9025e04c41e984f709f205cc2688545027a04fc3e98c9b086e31ea45cc8b914e602140078b5494e7055463580850ce6002c8398d7f229122e60428673001604cc27881210bb6116422e8155001e19545aa8ac319221b2c2a5917e90e709c4865470b8cb2445215ac2712179065e015854905de065415a819703262ca490c42b58056152415a84fa85e338bc84c8a731e55090e32b917c810b090c04282f10e1636ac0038a85023637dc590470b82aa090c04282f110e6147c3858d9090e7421408d903885e30214439815505e2452a439c87302660214003851f15b62d2446091d9235e0f4c2028b31117231f479248b99a7a351c590487382aa02140038873218e3a9c590487382aa0214121851f1d520b3c4ae8b31101a22548ec812f02620f4c5cb84f702e604fc26885fd10e502160aa8243010a22e45608659161d2b06839811b204d237e10488de927319646c948df841604b245cc0850486001c46f8b5d1171237e6d684ff0236375459048b9810a090c0aa81aba0c6046c80b40858356196404247498ce243a2042c08521d506ae5f18085810a1d240d548759c662c820d5c65903551fde84f867121351d2628f8b9f1691021604287488f470be4149823a8cff194416482d30cfe2ffa2d5cac10b551d260aa8611800e16ce84c8e2f164116be883846d8ce2440a1f6c0671f010aa62dd860e810b0214121851f059e257422e8155000e002c154846d08de2cc440691d9025e04c45cb84f702e604fc0e485b3193616bc13080bb1ad10aa61548155220d0aa60aa867122062cc42dd8d60810b184404283ed0cb2001c15490b0810b0fb4099851f0c2215240158adb1692324446088cb08ba201442391af0fae0f4c20280850e921d2e32d865922bd02161e98405000e0b5c2f58085025e1e8c7784749801e001c58a8c7d1e8118461f68be2880f001c20343ed8fee152428f8b490cb623048d783d3080a211c4028c9115b604cc003816d07da101e5a08c7d1e450fb628f8adb0a9232445a488c1100a211c8d783d3080a05b4099800f000e1c0c1f68b15080e34f46dc440798fa3c821f6c51f169223048d783d3080e232c43688df100a230c2a482d310e21b9437182c5025e1d2c3a4877b0b5a04dc1f6861082db1174003800b059e073c110812f026208f4130808d02da072405d805d1ddd1fde09981550fee21d445acb41218a195c860487582aa0b3c43a886d05860bbc88648758a3e055446582cd172e13dc2dd854b22f11fde1218875001e2c5438184f10a3e055400383c90a6e2ffc169887105d208e4127813301ca11a412c87f690eb147c0aa82cf12ba1f7459888cb112e0b344068b9709ee0f4c098812f0b7616cc2a084d1027e321a439c5af193521c628f82d3192e2b0c66b854510d62194406889511be04c409783d30dc617dc26885ac90c3139c316485d8ca2214611d87270e5218744284853847a19a233fc7391b0635ec2ce86450cf619e6335862d8576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c2bb4b5f855a08ec1c681b696b316742184b29965205fa5aacaef00bd22662048898855b08e4156823a9673094414882369653166c2d08514963f0ae408c4b0f84461bfa57dc07100e6178a0fec38902ce07f2573c60b0f720a9c355922e95af0f8c2994ac3878a31ca560c4350bd22ace44288d50b891af635586bd18661e9a15ec4ef05792a16159930c94e738b4533c6591c81298670f8a6714c20b3c3fa8dfa94c30ba45308e1e94cf387c17482c914c334ec5dc492d86be07721bfc31312590c3e187837e84930a44124491b8a42246c8e44a198f1a19bc614876d0c2e177a503c52114c124b62cd92d09233246449649ff93fe281c2de85bf22d9281e8b885c122c927fe84190810b7641fa4fdc9fb20ba41542dd905293f7436c2e085bf2191277663784c2915b0074117414f915a053a2bcc5790aee165c1ff42bd857a04524aec6cd0a2d24a61c382b1036d0db6127822b06da4a5a491c55b0306058a482c6a10d3a231e1b2879891731b3429685148f8f16543e348b589fa2afa445c5950c260a3243ad2270cd11eae3d5924290e70ba4963485d80ce119c21e482d986a49ac22d481786aa0b723fcc90524121dd23d5c3e71432145a3bec51d17251dae30d84c08ec3490c3acc59505191d4e20f92bb0cc91d0624083e281ab481406a47338a3a19fa391c4b505691c1603c904c88e701c423946fd89be36fa2dbc4eb0b6d1bb61e28ba88d6b19cc35a469b8ce64452336c06b1565127e338849e8b8f005c2e346478d9a472a21bc079086d0ad603c82b483cf08340f3447393fe1744644432380c63f12178c2cf10ad0b361e191a085771b2c121c66f0fc9065e3c6876a832b1094335415589d64b3a09ec155027a065c0ca8adb1e6d06560aa813d0266096411b89d3070e0bf418a866b080a2b5a0aac13d02aa2b9c3854155827a0f140aa826d049e2d5412181950e722c5431b89b90ce213ac96793090456089c11642438a922b7c1668f38832b2b6c79a4155878a04f409984f116aa06540aa86c9162a19c415d84050e66146c6128d8306c21e6a0aac15521462b7c78b415584862b7c323815484872b6c5338f64832b0f145aa813d0a9200b412c823713a60ba45ba8155226e1ce458a86370cd619c423941558056152428e8b7f118e232c85382d11ca6395c0aa419189d6165c218415590361f64436821f04420554162829d05d60bb4191888282ab0644163413d827a04cc278815505e2152c0ca85e70486183c01186ef0cae4452307c6571e65090e27881330a960bbc5ba8bbb00660f241f882431f910656178854b02aa0f0c09e8133006613c41e485e70c1e090c3368023032a1bbc030806519de00447c18d070032426a336c2ef0a96325c79a460f8a960bbc5dd83c300663be4011819500c201940088fc51ed2147468380190e450bc60aa813d026613c417885e71e6e008c66291188bcf26d4353842504b2186c33585990aed0bc609e813302aa00cc27883c904861d847e3424384e237c40dc8077096a19c41ff841f084215dc309861f08aa0df4051849282ab04f40aa854b05de2dd417885e70046090c88786cb1e56152c0998259046e274c1c382fd17de1d0433584050dfa146c5c9424384863caa2f3c54b0dde440a178c1550a960bbc5ba82f1221e0fc61e2814685e305542a582ef177600cc1218f2b00460654032910b1f023eec40b81b900324262121c26d0486205c84c4155827a44320a3c673123904f6178813d0d9e05542de8133028e179c1f883c3243a1eac79845e78e7201b40118ca70dde179c435853b0a361ca46f38d8287e30fc43158f4e828f16f42328c390c1e1a6c457851b10d2475c6c189050592051a315c73904b208dc31b866b08e713ac98443f18d9e13c490e878d001230941f8851b05d21c1411c82591a662c8478d42f1827a0554178847300463312239c6cf078648743368473172a3cc2239cc8d1ebd0bc609e81550c5611cc17886ed172a430c1368f508ddb42fc1368f4e85e318ac367921d00120bc2315c0230bce1474885447382aa3cac12c823905d2442c4ee8b9087e33094042851b05921df209ec13d02aa0fc45ab8cbd084a1bb40118f3887e316f4036832b197a20b443681439aa61bb209ec15507e216f4036813d0286147c31585e7004611ca09ec5bd00da14745c885e7118a232c011882710da04f423943f182aa16f4036875302861d6428d83f1221d1d66315910e8ea7191c8874143a3020cac64e8f5104b208e41748b75058e21ac41581430fa50fc619583f082ab0554325875307861b3c90e87590ff2426c39c9297049e26e431b841f26111fe684d911710ea09b428e80191e5a2ab47c1802316ed1fd612f8015045d1d866318cb68eb3341c2348c4707861b3c90e87e5222e1ce43d587f50a3630943ac875f0f1e1d843928727005e15ac17c828d036e1b1420f867a8feb341c88b8aad101e13c41e48f2d1ae235ba3d5c9b5084a375a3cfc00916411d4e0aa87518c96440a382c66f0e09193e28e82d10dc613dc32782c28e472ab46318fa88e0b1ce4367878d184a0214164870505d21c9c39487ab0b2a15d2382c2c3190a21ac1308895111519fe4658b5e8c9719cc1e292228c571ce4364832b0b7e2eac32088c511960b2448f886d010a0b1c3bb82e90ff21d422a2c0651aa6) (ReplayFast.packedGroup 6 0x2bc08d81d3006603141f28e7283171924321820f042646c2057c0af0c92190c1078213089102be06281d3041e084c0b1816505d214ec5388a831c4e03140e9820f0426058c0b2853b05d229c454180af178e0aec1e1851f1a5e062c27b82c91182232c8d7886d058e0c8401789e5089e30b24f2c0050c86177c8ae89fd13ca08c470649e58a3e49a4648846f1ad502be17483c300222a4419c80af07e22792548c20f04222a42541c20f04220f9463f8a83152306f460081be95070f943268005178e01e41f382bb091d29c6109820f02ca14ec0b182e9018a074c324864304220ebc326851b0a6613dc465886d058e0c841f28c7f037a276403c890b89821dc21f2cbb90671062e107821302c60594174853b259103160e9820f075e084c062811b03160b3c1698e131d3e242c1e18d7502c6059447e82e90a7635041f284f7119621b41638321005e27642d480c31b46008493c43e5842a0844109851f024e04a474189a1003a03e40da8da28317046c0e98215041e0844109818b1d3e058c0b282e90a760b0c43591d909ee13ec28f85a91d0606fc2e3806117c635046708da28317046c107821302c62a440b240c59baa192429a81d3041e0ebc1d3821303160b4c74f80c5024604a45258189066a2a0a062c2d3059e384c3248535075e0e9c1f280c5137f16a45bd40c58422083c55c8215138e190c59584f90186177c46582e70fae03146d143e58c9214d428f8e8308360f920c5c3af076a0b843248535042a08441098b610a3e14847418e9f0b8e35040c58a2f137e00dc20d8aec8317190c10a820f0422084c09281cb148235d40c5809d0bbe29c25b0c20f04222bc45b0818b031247720e9ce9503a63b2c32b8ec297c70b9c03a8692978f0ce41078211075e0e9c5f1833700f206f25dccc79156f19cc34943398c860ce24f4c64b17e1279600380050c86083c108802f037a177a4e2c467185526f62358cdc90073adc6158e768def085410786f7100626f404689cf01a227924dec215041e08444de80d11375200e10782110116032c0448aa88def04040448ab68203085410889e9011a2712074c3b9074e190c32680e90976040414a92970ded04060808215041e0ebc1dc80ef100601d4037885315560a12074c10118de15942018401178e1bdc321864d09824a5c0748bb915c931be08086f70d260f0c5e38be3243a27f41d783b9050a31fc0e98d72978f1b443678be283a7083c109873b0ae20592080c1d30202201e429807515c9040608086d3078e074c1d783b9178e040436983c703a61bdc1da820f075e0e9c1098a17160e0cd44188c6f005e195417e850b0a0a1d7c11c8b0f044636c448c8e2105a63922080c1d30dee0ed41d3869300ea04044034c719cc20b4c75b4bc780de2f1a637c3af07720f0c9518bc698d701d40df4c398cb635122a6c5490a9a3b2a619c16f1a692b766c08ce51a3906ee6998d9518463a6a080cae5041e08441d38add0d2606f40df8101037530867108e4f1c72338c72441d383a61bda5ffc7e90f992e965ff8e8f174a3a6a5ffc49d09463aca572c853142e2f8a55bc20f04222b940648ab697e3047456e49fd875e0ee4142807113f92f8e32183af074e0cdc2ee802e8d27190c1d783a70d25285e1078211075e0e9c50b4bc7a43a0a125dcc3c3075e0ee490e841b13fa0a1256ec643075e0e9c08d86928def0ebc1dc827f0dee09f4140c2150422002c56e427d8dee0ee41d7827f05020854108827d016a003403888530cde20ec32a4ba5893612846ca483b90a6190c36985df172909f61dc83af04fe001413e820f04220e9c5d2883b10a52e961dc83af0502002490e4b7f89fa00ba429c6430bc62ea23c0c25900ad1bde04883b9075e09fc14084891c4d1a4e19a8bf08893058c0b2844585f615ca13dd26f0a4e47041ea40918792083c10883af0c9a0e9c04f848d01221104222802f0dee00cc13d811f1c7109ee01780af875e0e9c19a4091815e027c130845d042a083c13d800b01de362c6ad80911a4d09ee1d783b9013e0a14349864d07921234321820f04220e9c4298449000a116c3c086cd0d960cdc13d485390a60ee41d7809f04fe0894057864d079212341e282850d321a4c32483b50caa19a433384310e861c5420148538c9a0f2404f848d08930f141d783a700222b0c2248b7a8def06fc19a427b837a1782057c09f07720ebc47e827e813f214c04f83c904f627f450d86f7015e2dfc5d24ba9980600ba281c5030ca92e960088b91806638e25bfc01116fe195250dc3af074e111c3398337005d214e04f80af143611741d783b90502120c349869910a5286e1e4826108ba1934219848b091a09ec34980af013e286c6fe4b078c860854107864d097603ba50dcb91160e10cc321864d07720e9c25d8b6f052a08dc11e89d518411d9e0128a1a84fb190c1078211075e0e9c5ca87670da60cdc13e47678c86083c10885df0bba1d9c0de4b958c92190c10783af0c9a0e9c01783bb06692e461e187e5002200cc5bf82191cc92dfe1d783a716fd214e1308e07160e381c1d783a710a60f0c3f2801100663ab45bfc11f0a1e2dee19a802e90a734d41e486490c9a10c4747840910a63082583c21504262c1a0ddc7670c92190c1078211075e0e9c10987e5066a06ec4f08bf5236121de43b873496eb)) (q (ReplayFast.packedGroup 6 0x25e4f88027004600ac2288d951a3a365c47e8d87016a025c6cd82bb1b4605a40698d4a82d3002c0028168812f27c401380231a3a084c10a800500ae08f447e8d87005636546cb8097157102d64f880270046347447e8d870056365422883af0772084c05a8d4b08ce2b5415d82891b3609a452d8135139d2b5647e8d8701a6368a04bc269012e099a564c023004e347255cc21504220a1c6ad41e78b22079a55bc5c119312aa603b8b6e939f0854107821116962aa404489ce942308541088a1117da021c58c4ab18422084c516808914b52a2674a89d91bbd291e03a8b069467072c01381e125c10506324853313e2083c1098b970a3e232c43687d7058e04ec0a08a4a93cb21ac90c82c51d9627561698b151d8d151e4f8820f042604ec0a08a4681ab03543e7450b85ce363a228c64904220ebc1d383370a8e388429c84510a16389c72a8dd51c920cac0e585271611142e71384510a8e192429c850b1c4100c64ea80308a17214c1d783b505c227c41d38337005e030c10a82111ab601cc05e8a13142e09842858ca71a4d142e4268e4905a6149c93789e5188511461d7850b178e0e9c19b802f0c86083c10884508a170ebc1d38337005e0a04544811f0a1638845198d5a8a8f151c5e38a899722389a418c8311cb5151e1d783a7066e00bc321820f04222ac45448451837a151c2288afb1ab600bc06185a913e2389c7198d8b08ce009c8de4a89875e0e9c19b8e2110a600bc2d489f11caa37541958c991b160b9c5448e2e9563002c57283af074e0cdc01782810d9a0f1c1dc86550ce211341428b6f019b0a546ad80cd1b1528ce4f8820f0422084c72a8dd50656072c5198ab102722c2a4ecc11f13b12a8601487d2942f004c50b80b494e3085410880e9017a19341dc83a70cde0a54245806f14e12a46006800914792a0e3378cfc94e3006c51e4547841e084403c8547037d2766107821113b129be0458ad4946b00ec1e94a17812228f2509c019013d27ae107821113d51e0608f85d70f0127c60578db093d701d40de49d98bae01e40df49c9813a03a24dfc6cf0e51244e1678e0a913f019c489403180fa1924326801b0061227628f8b928c7318e473248318066399205ac2150422004c05a4781841e084463546af802e1aba37bc7d11052478236cc5a924f11a4e4e489eb011a284a066c215041e084437b89f1019a2f040438ae2819b03240668b8c8a8f175c2ed8bc68893192432683e90891027e10a8211147a027c05a40af815e3882224c431146909f622e91a882d3085410880bd016a01cc13e40af82d202bc418811d041e084c0b182fb08923a8a228c075142d112632b8e9a82d302bc224816883a716a45648d4b14de369a0b4c1d3018602bc08e83c70c86083c1d783a704260ce40b4816502c615a428482e900222bec19b84510a8e2a1c34945478c860ebc4ec81b90bc5114607484510ca905a60b48339842a084c3c04169815e1b4c0b48831023a0f1c324820f0c9a0ee4109843102c60ba490e833904661b1c3344339846e4a5c11e82f11bf90a1e07480bc83a70ebc1d3802f066a084c10780af023a08440df802f000a0854418816902c6074c02c82e900ea0184190854724c5074e32482150c9a084c3c0843082d305a421581d282d302bc08e820f042605a414384fd02c90a1e05782870a8e04741078213005e0c845ca80cf0db105a6057811d02d20ce236cc16305d2498a0b4c0af1062074c14381690a8e0474202820f0426059429d850919fa1b6444f8a1700f200141f3845d174a0fe444e884f24fa38ca44fc643137e11442f146d9815e20c40e98213041e04740b2850919fa14ec0b182e9050e05a42a38405076a085410883af07720e9c2ea85d90ebe03a44df807b174a0a5405e83f9252e08dc22e889d113e0b74331884f10d21bec93e8c7105850a1e057811d03a60f1c321820f075e19341098165104a0a1c19c850919fa30244ec89bf000a01dc1f385e307b748742474339875e0e9c01785170da60cda143c20f015e084c08e8165074e0f1c1d783db09fa06d45bd4169815e04740e98215041e08442a383390a5a0f6c1eb8da302d221ac3e98061018602d40df828682d30b4c057820f0426335c16282e906422dfc0b44339815e1b6419c41d3815e0474107821303a605942b48a71067200141d783a700ea0cd45bf924294e302bc08e81d30426083c0b2816305d200a40028061248613f4017832124c527f69278cd683a7074c4df49e988fe0f8a4dfc0af106204741e3820f075e0e9c109816300220ba417d8017003a006c4df89e910d62dec41585a9018617543e980251a42345c5378d4693d30b0c1638321005e175416789e5876a0ebc1dc83a71c360cac6e849bf960e0a1c349c5470fa621ac16182cf0cb6385a2a3c02500523472224caa10ad20f9632c865b1db90ce632d8da483a7285c057418b8672192c34940c5a4f21f4c2d4886b1a2200ba057c0af17ea02bc19c820f04260bec4f48162815f031405783e90c92190c10782130ae605a4174818b0236074c32d8ee483a70f9466b83af074e21ac8ec89bf03a50f9632d8eca83a713ec27c85470a423b92062c0af07d2031408d818b17ea031619c80af07d203140c58339018a083c1098bf2818b0fc45f840af83a602bc08d80c506721b2c55b87e483a7) (q (ReplayFast.packedGroup 6 0x62e23f86a9000a0f8a053c0a7031606b475186591db906b632d81ac82831abc0a0427d802e06e2135c49d24f9078e018801b00de03a451e41ad831638ba0c9c6d30a21062e0538031015e192432183af074e062c00d8335005e064c20d8d2d0aee0dd428485d519fa00c4326866f1ab1064e0c9885283170ebc1d38b7b014e062a0c9c3a7014e0b9c05783b505fa0ee414a823a831700c40578d2d06ea057a069c49b1665033623f86710d39029e01883c103161b4432a821504220ebc1dc83a7066a00bc053809d0ce2111c226828515520332053c3af074e0cd401780c30b5200c41e0818b0da219544f88643041e193410980e910a6029c0c9801b01a628f4538806f08ba08dc2608205047a1f5c3e688b30fd210f46cb8d351866239401e419380620f04429818b0da219543378193000a027c32683a7091e03a432183b909762c1c066419380620f040c583af0da21954429866f0c9a123c05380e9076a0f8c1f391fb0a360b8449a841b028237546ad8dfd162639220a0c9f10056008c69940f3800e14141f340a780620f040c586d10caa214c33780e9075e0e9c19a802f0c9a005c053800b0a0a28f424783e6814f190c01883c110a6193410982150b8e12ec00b805900ae062c36886550cde0ebc1d38335005e083c00880a7091e01ec1f380f3035a198c11989be814f084c0188017042a190c32685c70976016442980d314e2029c1eb823b11d60ba429d885513e22eec6ea409f8aca34b204bcd3723ba34aa048c6cf00620f04326864b07b5020e1698918806300c40c98a1b012d00c60a080af0c86064c01889d90c92078c2ba81851c4e27c41da8211074e084c0198831151214cc04182fd0a9a3b2c1778afd14f6049463a408393e2064c0f18031030a389c0198a890056276403c8007013e35b4324853310620f1404b809108ba0ed410883af162a27541708ec7135a30ac293808315e105060f18193006201e44ec8185078a27c41078211037e06f4061832104d60504544884913c905061078211032600c403c81bd064206fc06185a913b20504713426b812e064c220803100f2276431c8e2683c7064c0188079012e083c10881e3037e11041ff840503260b9c04b820f042200c403c81bf088226d410280c304fa389a0f1c193006227647138219106100c601881e30326025c1d783a7066a0ffc220802e8063064c04b81e305ce00c4713845d080a109410291a883cb03649808bba83c700c40c983c5012e389c048845d13e202bc32486430c9a078c249807d00e6285c51e8a13000e079401584492406146c28f85271a6e09ac6a041e5800e389c0c983c5012e11744f880af0c92190c6998e0500460794901851b0a3e3a54135c6cd12ba14542238b150af504ae0b78f9f101604aa0f1ce2f13e200c410a821300561f5c44b81e304d6101412c805e84d7389c4ef809683c7064c0188671078a078c58a826b1c4d078e14489f10056389c01887d310d60a7c0f184091a8a35046918dc71a550a7e0c98671078a0ce2144c031032619c41e28289053e0ce632a86d103150a7e326864908620ed43a189b88513389c0c983c5162a09ae0f184091871078e4f8802b1c4e09f404b40319baa01a46c58e27032601840f18a17012e024451e82e700610796713809708ba27c40b78449159e3a7a0f1c0651ab5064e0f282890186078c14f8e270c9a025c24680611426192413586d70a7211744f8820f0426149c0b78acf152e292c0c98dd0853f34840368d348513389c13581e5012e11744f88c2b0046349a143c6d3243909ae719826b03c6030c2d4809708ba10f413581e30186079442789f124f6349a135c8531c92193404b848b0cde389c048848d15222472102cac913e107963268097091a389c50b8071001620ec0488a910916487442941e3812e19243218215041e0844326848d01d20eec003923c811b02344d24169842a08441098087145a022c4d04097812e389a069c21504220a1a04bc45113e20ebc1d38097086e034c0b4806303c60cd401785a91465078e2288097086e37520b4c451012e10dc0b48dd4826b152409a4169812e05a403b8d8a82d3114404b834302d2366417389c282d3025c4f8813d0a1627c409e81690a92397a0b4c09708a219cc22c85a901a601944f88e2f026b00ac93c40d39ab6025c22880730686114404b8673078a27c4062c64b123a308204bcab913ee025c2338e32812f025c22889f101a603a404380b5026a04e409b8dd5041e084403a89e11c72031471040b5816a273a043c2110426021c51b40d393e2114404b8d8b004e30ac0748dd501a6048472440d39c6638f44f880270fae225c93492a9137a46a428d8495093a101498383ff1d29021e10a821314b6021c4d740b5842a083c10880b5156a021c4eb40b5842a083c108808d011626ea04bc0971572114407480b5024203a44f8806500061fb45bb88b3041e081410882131a1638cc71e846703962de45688ab5011e28dc291852508760a7c13581e503c6133c5cd40b581d22ae40328097016a119c6158e48816b192429c8065042a084475b88030396149c53789c6812f38cc10a8097041e02d407680ef092a034c2338ab881a727c40118001042a083c10985471a4e10ec45591af07a2101402f823316d604d453b40b593e2008c69380050671) (ReplayFast.packedGroup 6 0x16a1d8c67304e100be0178514875f0d54057402f805e1eaa1d4c02f1aa10e9e017876086af00bc3ac4351805e24a219fc02f0f8d0cf6017882c867300bc445430f805e0c3a189c02f13b90b9e0178b5e85cb00bc239429f805e1e7a146c02f12290a260178b20850300bc6574277805e18d213ac02f19d1085601785ce842700bc35a4211805e09d2107c02f189d0816017857c83c700bc13b4113805e044a0e9c02f094906ee0178356809b00bc02641b7805e11820d6c02f077d05a601783bc82a700bc1db4141805e0ec2093c02f07510406017835081d300bc19f40cf805e0cf2062c02f24d5030e01782e4816b00bc14640af805e06da053c47f0511025e4e9871702a60c4c96c408d80ee127a045c07503f232a2043c0132499020e0f98ac5006305941898182805f00c41088215005e02740538071003603a4059402f814e00bc03c8e33014e00bc03a8d8b024e030c3eb88b3010e117421d84a11c8500be04189f1010e1934045848f0056030c3e9886b005e0c84046866f00620f044f88e212432488c727402f810627c404b85490056030c36c802e812f021c22e8083011627c401580c30fae22cc053820f042202344f08ead25fe3b0a046c087011627c4041802b01861f5c459845d175216a421e8e32811727c4041802b014e27640458321005e16a40468e3881230f0458a408b93e2020c01580c30fae2284048808b00620f041d783a7066e19cc91183e48117029c4ec80c313e2020c01587cf104e356c0438215041e0844109802f037a16a457f85db011a022c0e98d37012e03e44d54091815e190c1f48649014e27642ba89f1005600c41da8215041e0ebc1d38213002e23f402c840505ba02445d483370b52249c04689130115024605389d913e200ac01883c1056a19cc24a9223019d020e4f88215041e020c011812701220df40a04091842a00c41098b070b8e349a041c0830b522ea41078211014e020c2d481c10642030c3e9886b010e27c471092190122393a046c9f10a92030c93c408b818627c4732854908a1021e0628d8b1ab602340628127014e00c405786490c860ebc32683b9020201e44ec81ad0aea16a4043828509861aa2043c0c3006227c405a808701f2022c09c86dd06710406321864d01d212f45d28100810f27c405a8087027208541088692811b356c1098031042a171c69383e9010616a40d680e9037627c407c816f010f08541098087011a05a20ddc0c51b1506b605384371751049e01889f1042a084c01583da818b029c03a820f042206b40df80c5024e2c1a045c08701162ac2080c21114220404045808915a506b606285a901060fa40d640c5814e01d40618031078227c4324820f04221e0421b8b6f092a2ea42d4844d010600ac06281bd000e1f5c1f383e3114214d42028b15019f15341fc40c5814e10dc60140c3814e083c10883af074e018406181c1037e031414080cf140a1edc19b40c5814e083c1088061018606fc0038031042a03144e480b2818b033c01880a7041e084403080c3037e047c0e083c113e208541d783a701de078c22180c5066d049e053811f000e00c4324841b15ae057a04bc0a7023e27c40b78d368107081404180c3014e083c1088061037e047c0178321006227c410a82131c5e171c0938139012e2af2093c0c3041e084410a8213136e293c51c80c100fe049c0dd81e383c628120ddc2150426030c4db820f149e03041088a3900fe148c093c031042a084404e82e71a95020e14f82050a161f5c72f82050a16232c2a38e8f116614ec2bd812701063a542908e9f0376001c29241bb80620814285854703760b241678e0501d224d20ddc205053e142c4f885470fa621ac74780a7076a083c1d7821319be0b14480832105ba23f44f581ba8107029c01889f1015e0ed410783af074e084c08f851511721b4474f82e105fa020a093c205053e142c3e8880b024e14ec0538031160613e474f8e95023e22e22bdc205053e142c3e8880b024e00c428d8b0309f23a7c2968e948a8f081428580a7030a2a2427c851b040a0a7c28589f1014e0614544854b1d46049c01883c1076a083c1d782130a423a7c2a38cdf028a240452782dd162a111c51f4547840a142c4f880a7030a2a242a58ea30a423a7c36480310a36049c1088213059204a416786ff147238142ed89350cfa28fa093c205053e142c053818513e204fc72f854715121f5c66f88cb024e13e22a3c205053e142c4f88e5f027e00c474787d70fa6232c459886b02de335c6998e9f002e1496900803107ce47ec28d84f91d29148e29d86430c9a4b0a285cd5500610a7e102853b006234b40a042059c5e0a7c0188211042a027417380cf0426171c10280a713b249e471c4451a4f239921edc027040a171c6ca429f853e029c10a820f04220f6c0f18075140a278422887d7116603bc24a9279087e3ab2228c0a700ea00c44f88215041e084c01180ef092a11442e38b0688a334dc50a8d3487b70a7c7178a81014e00c44f880af042a084c2e3820507b62b746c7927905de36646d284498aca4b921edc213006208542e38e331a4e308c721437599da00f219cd2791a6d0a7e4f88807053e3a3c6ca802700d61f5c4598ba5087d0a7e01886430c9a242a144c41b07bd06b652380a6812f27c40b78123024a025a0a0c1410061)))) (q (q (ReplayFast.packedGroup 6 0xd94028836706b60eac1a083ad022e1d7403780bf016a2b344b88011104a028c21887ab17a2187c309855f0f522704299883d23fa1c5a3aec0b500de0d841b28367159a001c05d875d02451eae66a84308f5317ec5e6861f0c262d1c4e0877786de07ba3aec7ab19aa31b2028c3ab0b4a01423acc7b317c11c5e0ea80890246279c028c05103050e7e1b2836102e2080c5e9835b179a0dbc1b38acd108624f43f6839f179e02d4317c59d0b4a048a1cfc30d06ca0d841b38acd0fc605c43de8209075a163c31d84d109ae154c5e8430d86ca0d840b8820317a60d6c5e6836f06ce2b340c48971075a18bc2f985f70bda2f545e88bd90c2a110419c80b517ae16842ce8a57179e04e418681ed107e208438b802d006e279c08c80a30132004428285dd0ebe1d7432a417186ca0d6c1b08bcd06de0d9c5668189074218fc0b885f70bda2f445ec84e909ce13744f38bdb17a6032c0f78841253a2edc3558be1052f1d6c3d94171898e0d941ad8361179a0d9c56681890f7a08241d58777052e05c496688630b1e16142c98bcf17ae295c27281d9073e2f420b8c4c7179a0dbc0c487bd041207bc0b891fd110a163c2c28bcf17ae03a42768bd30196279a0b8cbcd06de06240f781ed004e131c14b851b0f7a0d040ea806301f61f4c52b89070b2605c43cf89170dca1cda14bc7bd04122f542c5863b0fc603ec0914203852e080a2b1c36506b60d845e6836f06ce2b340c4833906ae2f6430e8be106171d343d384a10b890a5e1b0836506162f5c1b38acd0be61ea42ca8bd484070d841b2830b17ae0d6c5e6836f06ce2b340c487bd04120eac2b18bd50246162c0ec80fb02660a5c10189e68ac70d841b2830b17ae0d6c5e6836f06ce2b340c487bd07560d0419c859506ae2f6430e8be10f92164c52b81d90266158c3ac47c986ca0d6c1b08bcd0e9a0dbc1b38acd031208241a083ad0f92148c3d38bd10d56154e5ed84cd8d2a1b1a185c36506b60d845e6836f06ce2b340c487bd04120eac1a083ad0b0a200c41e92cd0fc647f42a981d50952218c03e8bcf099e133426489e717b62f4408c830b0d2a22f22a9c3ad07560d841b28367159a0d6c5e6818906de200c41f88cf0b0a0e842f985ed17aa2f643d4863d0b42167452b8bcf02720fac2a987030e0e2f843ad87b08f530d941b08367159a17b45ec87a90169200e2c287bd041207bc0f680bf019604cc09c89e714ae045c0168051179e132c1f58413114a236c2f992d917a91f261048937127a47f442188e703aa07bc267807d017e1f223d4c36506b60d845e6836f06ce2b340c486130c2e2f5c5f085850e0e200c3d4893d108607b4099814502722f2c4818a5690070d941ad836106ce2b343de8209075a1aac5ed86c70d2a2f442fb84c910c616b496680fb14ad1fb62fd86210c2a186c5f08bd917ae1d3438387a48eb307b441e91fd259a1ef410481d50a661d64431858f0b262f3c52b83d703062f44028808913cd1d6626584c9179e0f5c5e8457f8de21d0a1cfc13306ca0d6c1b08bcd06de07b441e91fd0fc64b3432284c706ce2b3410483410bee075404489e709de13b42718bdb179e2f4c3df84a910c62f5c2c7859117ba295c378831f0ad214d219dc189031e2d1c5ec861904010a5e1a0883d23fa075403e87e3259a0d941b0812912e2146c09183ab075a0a5c0bf818300a2010c5e78589073e18ec3df8bdb09de0af40da833b0d2a1d64249439f86ca0d8426384d109ae2f445ed830b8d2a4a2424942978c8a169c2d2859b02322f745e78bd7009e1ef45d984a906162f4c43f8aef052e2efa07dcbcd06de062410383ab06820eb40f681ef026602fc0bf817b03e20764322857f0b4a2f745eb8bcf0f7a05145e580fb13ce013c08a8bb300fa0c2c0ea8833167620e491a839f09521cd414b8bd30e061c1c5df8ad917c103ee3de8bcd06de06241038341019213645df888523fa075407d8889061608cc5d947cd89a222148fe81d500fa02243e4c11513cd0cee091812917a220f496691fd03aa01f408c805107c22f3c26883cb0b12377443141238246295c0928bd4824704a40918a5c8407081c26780cb0c1a0cea0c0c3830405012e02581808f8f054496c47b7982206d23d5cc6d07ae139405a855f157d0c7e2d3831f0e851c3e38787a48f3f082c2c988e68f031c64922450b89b6142a3b0d099220e09a47c047598a3610146c24717827205da37fc6d10ac21462020c0410eba1e6236cc355070202ba1d4c01d046e08e4456822d070e0ea235ac6a90736033c4f446afa3ca0ce41bc469389c62c7a33ecc350ace12d425983130a2519362d1864989be02d2321c56b080518e61958f388c6b12241f341fd83fa08022e7cc61216a149c86b45c7a1c2440419590608afb149c29090f68af7147c87e454da43607522a3c8b70f9114967b9826920d1148e2ff84c91581142e1538106897b0eb41d982e0894b1854201447383e60592230c1bf06b20cda1bdd27506f6159c37a8615188202d2228c2fb0ae20f962018401047608e433189bf1a2a1caa0afc0070ee234b40af81cd0c36083a12ac00708361dc4696861b02d109461288255015d0f6e21383e2877f186c1f184dd074d0ef655d851887731b34296802e850f0f1c14343b78786004c4f7825f14ca47c41da416987c612140b443b5884a) (q (ReplayFast.packedGroup 6 0x47fc35586ad17a62efc26f82330cd1041e5e885f7041224f447385870b6a295a065c63f08f61a3c28185dc80a30eac01a86450afe0d941b08971020d00d61b0836506ce2b341ad8bcd12e20eac1d680510c4e18c42f985f70bda2f545e88bd901962f841b8803517ba167c37880b50afe18543818bd3099a2f6c35591ff12764a7435c86770f2a041e3af9222806b0d941ad8361179a032c5f0837106ce2b3402885ed17b217cc5ea833917ae17dc5e886330c4e25c41a083ad07420c343838b470c3202d42d08a5704062f6c0838745121a00d2101cbd70e0e2f341b885b9054e0a6c4f38bbf01be0a52083c6950f2a1bac1078a550915032e1b2836106ce2b3402885ed17b20e8406540fd87420d941b08367159a17b45ec80cb8c2e0a5a028c36506c2014407e80cb06ce2b3405a86650b4e041a0abc6070e0e239c49e89170f4a1cc43a286d70f2903f6065836506c203f40ab8be083df05640ec4157875a0e843d987910d8d03f61b28361075a03f42668bd081fb032c05a836506c20d9c56682a306160d9c1b28361159a082406580fd00a22f3c0ab8bdd0b1e13444318933016a0d6c5e6837103de080c8ff41ef86ca0d841b38acd0412032c07e8051179e163c268888711461e842d681ef14ae2f5c2d08bd507960fbc207430b86ce0d941b08acd0412032c07e8051179e055c5ee858f09a2218c49980b506b62f341b887a504071c1c10141ef86ca0d84065836703de2b32151c60704072f5c0f7c3570b36048a0abc3ad06ca0d844b881570caa1a2436341ed8e7e02d20abc0cb0dce055c39e80b482af0d941b08367159a0eac3a1831f020f167c09140fd86c20d944b883a10f721ef45f08bdd016a1cf43d887570729032e1b2836100a22f3c1b38acd06b62f341a083ad0c7a134c0658bd1020e03f43df87b917b62f8431280c50c2e2f4c5ec81c1086a379452a8452820f18f41b28361075616242c785830b222f545ee8bd714ae1bc42bf856f0ac2483c36e853081fb134426985fb04121f3431d80bf0fc61ddc5a386190c4a188c5ec8be117a61d3456040cb86c20d941ad8bcd06ce2b3426985fb00a22f3c1048341075a032c4f380fd168e0dbc083893f02ae07b431d84d70aa507b61b0836506b62f341b38acd09a618f45e787b917c2031430b861d17a607045eb83eb07fa37820abc63d0bf60d941ad8361179a0eac2c4858f0b062f545ee8bd70afe184c30e870317b22f843a687a4820f0d041d688390fc607543bb807d017e045207ec4d30412186431286230c3e2f645f08bd317ae1d343dc8371095221ec19740cb86c20d941ad8bcd06ce2b3426985fb00a22f3c10483ab09b203f40ab8a570b22032c5a386250c46187c5f08bd317ae1ee41f58cd8819718f42fd836f020e032c5e980c50c362f845eb87b9027227ca083c1ef10824b343ef8863073a041a0abc36706ca0d84566835b179a01445e783ab01fa13642fd820902ae2d1c07d81ed10820e7c3ef8bdd0a16041c5ed82a30cbe2eca0abc63d0bf61864312861f02ae2f645f08bd717961d343dc83710b06298c38741ed89b218f42fd8209019603ec5e992cd018a186c5f08bd70f72160c43140fd8c7a031e01680370306295a028c36706ca0d84566835b179a0eac1a0805113ce0cec05a84d30616075403e808917a2031c016818302460f5c4aa87930925031e1a0836106ca0d6c5e68367159a082402889e7067602d4269830b03aa01fc0448bd1018e17ec1d681ed17c218945a3836f03de21043ef80fc83db0d041b0836506b62f341b38acd041201444f3833b016a134c18581d500fe02245e880c70bf607b430c8615168e2f4c447820310822f743ef850b0cba2f6a0f6c34106c20d941ad8bcd06ce2b34104805113ce0cec05a84d30616075403f808917a2031c03e85fb17b21d340f685c30b8a133c2198bd707ba319c30f87930f222f540e08521212107b61b28361075a236495580fd8a16154a063c07d016a17ec07e81ed168e186431286230c3e2f645f08bd317ae0dc43a680c7099e2364468887b127a0cb43878cde83db02d42fd836f01962f4c07480c50c2a2f5c5f08bd90f721d3426788d911a623443f18863127a07b42a187a4899f170c2e284f30866319c5ea430b979a2b3405a84d30bf620bc49992cd11a6133c1858b4706de032c0f68bd301d2031430a8bd717c22f643a687a50a96170a185c5fb0c3218943118bd917c22f4c1b8830a899f20bc46992cd126620e45e68acd09a617ec10487a917ae1ddc5a386190c4a188c5ec8be117a61ee41b8874d0f4a133c2e1853f0c750cee1b0836506ce18bc5664087830a0cea028c36706ca0d84566862f06c20d940288367159a021c09144d38312063c5a3861917b1021e1b28361075a021c08c80531766014452b875d09a6158c29c44d386c20c2405a85fb06ce0d945668209075a1b5c3c986f10a5a2f7424987bd0b262f4439b891711ce134c3638bda8ebb14cc2b1c3d70db9021e05a836106ca25c40288a5706ce2b3403e875d005a011c029810b17660c240928bd50ac6021c038811f254e02ea2b1c36506c20d041b38acd024a2f541ad8bcd07420cec0ea882f106624cc96688d31042158c5a3861f03f62f5c099858702ed158e2fd836506b60d845e6836f03da07bc09c8bd70c36158c5e9475d86c2) (ReplayFast.packedGroup 6 0x10ac00b92890dba025c02d84e90022036c04c8102859b057416642ab8da214542ab80b4854f175c240847900f214a405a82a30c3e188c60742a3838e0a6e0df829786b20772101c46f149907d607188dc83df19cc0eac6cb0fc9063e5a682f7071a058a0c0c46f04d21a1a0bac1bf030207120b8c3ad07660b7a0acc159207e159c8bc41598aca15a481b41578baa145a0a8c5f906a60752091c6450b321004261410987420eb414a4107a4a20aac1d0829482070abc08a40fb8ee234b437a861b095a02d2065c6150981031e250806b104502268ea8ae9063a340c69640878b2e02d2028c3531309012e10485f903ea0c1201ac36506c20d6c1b383ab06820e845e68acd041200d4263864500962f542f980c700a2279c27784ed09c613a45ed8bcf17a62f443df83cb024605fc0c180cb005a236c452841480a3012c01a836106ca0d9c1ad80f707420d041d58bcd159a031c5ea85f30c8a131c104812302fe060c016808717b613ac27084e7179e0f845e98bd1017a0f2c06580891ac6014431d408782460eac3228183005a05fc09983a106822f340638bd50be6131c10487bf010e02245e884e509ba2f3c5e980cb10c6236c96688cd114a03ec5a3815917ae0fac208851f0aa1032e302860d17ae05645a34087854e1efc5ea85f30c7e131c104897100a2042431d87fb23fa07540c28189031e021c5a38bd902b205445eb92530c0a12bc5e940c797aa17cc32285890b1616342c08bcf17ba295c5eb84e509be13b4275878117a22f4c4f38bdb17c21aac0638717031207bc5a340c7906a4a745db404b806a0d941b083ab00962f6c27584e7179e031c2c7859117ba295c37885b4818f0d9c1b28361159a00d40258bdb09ce2f442fb84ef13ce02242708bd3017a13ac5e78645098e08241ad8bcd07560d041d080c700a222ec06588a90792104424b847107d62f6424c8bd70c7613f468c801715ad032e1d0834106c20d941ad8bcd06ce2b3401a84c700962f6c27789e709ce2f4404485f7075619142758bcf018e01442708bd3041224c429986f117ba1ef431d84a90bfe2f5c27e8bd880a320e495581d5020602fc043404b806a1914263836706ca0d84566820907561efc0258bd90bda014427484e509ba279c5e78bd30bfe032c5eb858307d6221c45180c70825032e1b2836100962f6401a805109ba2f4c2ff84e5179e13a44f3835b179a0d9c566818f0bda1efc322863f098e08241d0810717ba163c473886311fe234c5db86ab17c21ecc3a2878f0195041e1b2835b06c22f341b38acd00962f6401a805109ba2f4c2ff84e913ce17b43df8645098e08241d5834107421bc42bf87810a6a1c0c38a8be10a0215a41b886ab16522b9c92f817514ad01461b2835b06c22f341b38acd00962f640c785ed006a131c1a083a117a201442fe85ff0c062f5c5e98b4709c6137c4f38bcf01120a9c0ea8c17106a02fc3ef88fb021200dc52b405186ca0d845e8835b179a0d9c566804b17b2063c2f687bf006a131c1048341020e2f740b88b4700a2279c044815703aa48e45eb405187420d841b2835b179a0d9c56680350c7e1efc0258bd900a22f840c7820909da138c5e78bd30b1e148c3a287b282af1efc104808903aa305c8fe80bf110a309c2c98a56820f0d941b0805117c2012c01a864507560e84378857f0f021c4c32285350a72146421380fd800e0f8a028c36506b60d845e68367159a012c5ec818f0bda00d432283ab06e21d34300805117ba1bc42bf87030f4a24dc46a80cb8b8613c429a40518c020d941ad8361179a1d341b88367159a17b43df8035098e08241d58171168e014449e88e70f3e161452b81ef17ad01463d287a70e0e1c2435586ad17ae2f2c5e98bbf01d627d2025c0350c8a0d9c1b28361159a0d6c5e6805117ba012c3a287910f1e1d6c5f0837101962f442fb810717ae13f429a40cb898e13a426e89e717a60a9c30586bc80970d941b0805117ba00d431f84c70742012c27484e509ba279c5e78bd3054e163c06587950cee11ec35f85dd11ea13c427e88cd17ae0fac302854f0e061c1c3d88be081970d941b08035009613a40288bdd0f7e191431f835b06ce0eac1a083ad07421e4c06585dd0bc6141429684fd0922055c57d923d002606f40c18a5701fa080c5f040cb86ca0d840258971088e1baa025c36506c201445ee80350c7e0d9c566897107560e845e885f70196055c27e85dd0bc201e43d98be1052e18a42c7859302e22f3c52b8b470f8e05640258010852f10cc27e836706ca0d845668bd10bee1efc01a86450c7e131c10482970ae60fa42568bd30c161aac253429786ca0d6c1b08bcd06e20d9c5668bd10bee1efc01a84c704121c0c14b844d17a6182c930429786ca0d844b886ea82af1e4c1b2836117ba00d431f83a117ae1d64083c5850f7e00d4263836706ca0d84566820906b62f341b8815681970d9c1b28361159a2f442fb805117ba1efc35b80350c7e131c104835b179a0eb41d0879501961ec45f083710d4219c42ee84fd17ae1614383860702e2497c5a386ab0d5a2f4c5df80eb0529032e35b89050c7e194433887b30bba13f439240518f7e1adc01a86450c7e131c1b0836506ce2b341ad8bcd12e20eac1d086f10afe1c0c028879501961a8432886710f6617745f084fd06e22f5c3968607020e))) (q (ReplayFast.packedGroup 6 0x10b42a586cb0f1a1be4337869d078e0f0c21a831902421cfc06180590cd210b4265800f00120d741d2827f01520a3402b81450f5a1db416a813e80b304843c6866f0d3a1b2c37c873f078e003c1e18009086a0c6433182b3244e121c054828d099601640a28543027d030e337869d044619a40619227051a258c3d6876c84470f041e184e5086102c61e083c5086a04841ae86cb0f1a1be418c866f099e1a74273833304460e44058854a84470d740618223016101361c7804c8723003c00681e3035e07741c28391037902c6007800d074a0e141c8827f016206f2199c3c1078a19bc3c686cb0eda0ccc2a5c2110919139e3c6866f0d961be421a831902420d74267869d09ca121c43a44cf8cde1e3436582b7024e02bc3b687ad0d8207b2265c599075e065c38c897a875f184c05a422d801a03d407782af0db10486090866f0f1a1a7c27386cb0df207b45fd80090cde1e3434f86cb0df210d418c865f0d8608b40a28617102e1db20a2c19718521eb41d740d191ca26c44d180d1134d04fe2d381f102d6186405a41398272051409f8a49148a28ac2a58a50827328c42a786090272133c53a8a7914fa1ee4265804a8a9f2db45b48b730a97181426587bb0095150e337878d0d96150c2e986170eda0d5490a454398520b5436182530cd114fe61286810cf514c63bf82c48a470b441348c83237d103e20785cd01690c7e3eb88a111660c7c38645158b7a308a282c2f905ea02ba281c6730baa114a280c47f13d216741f344f38aca12cc326840089df1b4428c43ef8b7e36a45d5417387de05cc0d3c1a724dd138e1e182190021136618d817a89af0bf405782b70c6d13562e8837889a7175c03c8c0708aa194425984ad0a2e0d5c28c41038836040a0ffc0ef03fe03c21c6c38d13c5133e53f814514a5133626c8884898f131c26685f10be62c8a266c4c7163617e465c44c78bde17d42fb8b2c895300e401d8940819325844a280c912d5129e25e822a893315f42bd9120892f007414444918c7e19142ba448b901e2422238c479016910d63658d788857001c17d8370832f1b2c3378196883b14b44ae4415895a3672209c08d00ee083c25786a8882301dc109440f8a320fde2af80b487df148416b88c887d7019437b43e18a421faa1eec32b00da17040a1c43f115e22cc414886902850f5e26f84ed01dd0efe921867b09ce083a1d9c4af08ad0e9e2008b7507fd0dbe5338e2d06ce38dc1bd86d106dd0e7e31180eb103d05a600d8168807f00fc69280d794c2274a01fca671c5a0d9c71b85671b5e008c2aa853b04160834103814b102a204490287e7007e00f4202823d073e0e9c06b82751b11035e106820701ae0a2c11b43a794ce0ffc716439f94ce324c716437f97fe00fa14bc7b7052e30721b3c36714e50dc60b386530e510d9e1b38e2508360dc46d7820b041a081c1cf8d25004610041ff853b092a052c40a8811240a1f9c01e823d047208dc1bf828b03ea035c4d180eb1b110e7e1b380b91c490dc61b38e2506e234b21cec4b50ee10e563eb8cc083eb138c0fa43718ae20dbe72686571c810d9e1b78e2d06ce203c5ad436f86de147c1b3880b11261a421b7c53b0a3e243c1b3c51f11bd0d9632c8f3286b70f14580435382c615740c1434180e2071a19dc06314650cbe32d912280b7096402d432d88063674357431f87f213cc21f430f800e0c362b2830b8a320c1628a82df8806310430a8b9d01690856039821485ab0d54187425589aa2c920f4c7bb09922cf20ddc5a30e85057e3358d670ccd051e30d83a68173005c3539289136a165430d81cd016902666e1912a811f0264894851b011e02e488e803321f2001c144909f028e13dc4608805108e0b5c42f8cfb047a016c79841478a7615246969106817302748838099225243a42808401080a0b4c003841b051243e484f87e1139902660a3911d0a5a43e429585011762023c28d8099220e100c2008275080a37b47e04099a1d2001c04c808f0056051c88e852d21f243a4295811f176204cc28d815f112e06ec435880d16c61f2c67d8f871f823cc43e18d49017106ee0a3911d21d214045d8808f05860b1417482ef065644ac8968739137d057e407886d17461f5a0a3c03321f202740af9106813b1964893408f8a36407408e911d1a1e023c88985bd09f22314427809d220e30bc24d9126811f0274883901d023a447401990f921d2343c003851b028e44a416981c30a6a0f8c3a085a108ba3e1c03281cb2392202440587ef0fa2023c01280f700b23cc20a3c00f028e407408e911d006643e48748d0f000e002c28d912d1756190419585bf118a0b241678827213e478411782311f0e07a424087410376194433186fa813b407408e911d006643e4874811b1a1e001c28d8255224e0b7c182912d1756190419585bf118a0b241678827123e427c8f08755045e08c47c387a105661f042408741013a44ac501841705aa045a182c67318f10b7e80e811d223a00cc87c81c305bd095680e811d223a00cc87c90e91a1e444c2de830522520b4c48d82551f0d0c1628d901d023a447468791130b7a13e4465803321f2001c29783050a7615b405a841707c611743fc4305860a107479843059a7e3f0413a840285bf001c081c3ff077e100204cc2cf0512427a04bc2c307ee33ea02dc2370782) (q (ReplayFast.packedGroup 6 0xecc005851880b30fdc02c840f077a0ff2018c03102d5028e0a08192808b0ae427480a3008a04621aed0e318ba418a142c4bd06ba0a12267c52d0d9a1442266c5190a261b344aa44cb8da213cc62d44c98966266c20544c7926a2a3c68644c5898a155425683f6898b36742aa83f685670acc60d435b81d2088a0ffc01b06b5048603b81ff02420ffa254c41b02d112463228535082f105c1ef84dd1b3903462b580d0890f106c09f447b88e2140c32483e2806b00d43ce4453881619c41c1845308ad11de33880790502115a229c4ad08190ce633880a708fe105419c839b08a600141fd89e88767184c30d845286e701dc1d942af836a01d426280ef055e0dca239c7710dea09d21d2c8b30749117e29082d311910f2e62083cb080110d601380231df110c61348f84883344943bc9120881b172405a440b88f602d21fcd22b20c10d2e169834a82733da409c8fa882030ffc201856d02010f2e21080b4877f11fc28083e7082614d21cbc247062a06ec200437797122e021b5c6cb0f1e1bea06dc5352485017628e837680af001402e805701b60abc47c434d8da2041428c431f80f2047c10943038dc60dac1818876860f0c7c22f8bad110a48d494a834d0e6a0e5c18387890dc90d3637186e1069a1e2218fc7bb0f7a1b820d2c31f07961c3207bc02308ba46940cd812b04c20f2c0e481a501ee02f21d7c01306b50eb63e787d7109e0e9644b92f0873309a47c443918b3213a41d7404f809e058a1c7c07501e90e2e02384ed02310e1617a92ec840b12048f28223040a0a945ce8417065b12cc05a4205840a11341964383986a02d21bfd1e504462ef42ce8375896e02d21b7c34706d3190c05a43678a7637c21b0c31b02f50d2e034802118a62be21a4c0350f2d076e0ed885e868f1064622431b86362c72199c5bd0b7e454a18cc02119e903fe65e832b01fd0c3e035830980422d0a16bc0271685096e29d8dea841b0b3c5b881ce84132bcc61842078cae43fa100c6571fb107ee04b8f2883bb039429b88f283b721348ec8dea834719ac4308664834300cc5c2411588ca49a41e8851b080a14fa082c7391abe1ca41c5810481af248c0b540958366097412d80ae807f081c1068209148226a4517803f01ae068c04a81db07420eb4100863f0229035e1048a2f03420eb41d0803f041a26a41038a4106de035c0fd81d7022106861048a2f03ba0824517820d1352081c520894b01420b5c0d0801085af08249328a2e807f08344d4820714820384539803f08050b5617d816a856f1ce431b866b09d610c2153c11d0cf9069601181a48543047c26941238b46048a041c11b0105022e31f808a834f14840d3429980da302a13fc11f054d005e00b8d3c82af1b4c0ab4255823611ca116c00f0ca9088e00d8740835b04740d641f58da20c3a0f8c59d020107a631287b483cf0d9c71b41cd8e721b2437c83611b3d06ce16d87930109014e2768053148506960b7837e832f001c081418987c60efc33d87390c7e19e20bbc65921f505362488338828f196483541458e5a1c9c248861f0b3202d201ec02511861524409803d03be05bc0a540b383660de201ec189007a02ca060c4e9260502ce46185490182101405940c1804a0512059c0072486146c0b788c1100a33ec4618813004a15240a688cb0fae052c1748659004a1fa41ba800b01ee030407784971f9a0b3c7d8403d8312009446587d71186226c2a481331182211c40288c511c2204c3f4802d07d2001c0058495039a0fe4202840d0816196492181470a3605bc0968cfb029a052c0e4834b05d208e411d823d09b207d401e807f02ee1d0423b80b304c212ec89386150d0623b454c417782ee073c7c841898a9200cc32c88c3004a23044238813000e05bc0a682e9047208f414490b7039e45020bbc4971ef105160b787e910262894678814c827f19e4332413984d23f0209bc4e10981049613491268243165c27680b481a3156405a40c98a42149c89f40c38162451c16b90aa81630b3c68f40a980d6439202cc141238501361678cde80972c9c431400980122fea006c7730c2e1db2004c43502421b2c3c686f9063230ec21a812106ba1b2c3c686f90632002415b80af06d2197432f86990e7e309400680b1078e003c1e1866f0cee1b5c3a28217035e076c02c87730eda267430b82a1009a25ec3da80f502d60af40f880a901a2030c4a68987130225f44ab897f0b221eec264804a8187030c4a38941024a250a061c4c701861eec4cb895f024a254a061c20d01864a543c1898d12ea257c4c889530b060a641a381e704a9030e06480c306922632068c3990c122592064c0c312da172c4a740c3841a160c26640a9898e259c4c78999132a264c4a4898b1306256c103860d031216240f440598242002434c878d016210d41ae86cb0df2197c0d781db098e0c6415b80af0cba1b041e3800f078a19dc36b8745070a0e0c16a8381032e177c2fd86130c2a05ac09f822d18aa01643c1892512564b3441080a912ce25cc4bb894912a204dc5d740a9815226244ac8125129d02a62c181391f360344064803b061205da02cc98d133e25d44b789791332254c25481a480131b2c3c6812107820f14337869d00122c3c0d7866909ca1232004c78d0cde1a7436586f90e7e0f041e28121086a0c6406180590cd2) (ReplayFast.packedGroup 6 0x10cc02c82870b020edc055864700da0a1c2c08465086a32521dbd3070892146c1db806b10de3ee21dbc43525ca14ec08f86d3075a0edc94590fe81330a1c45f80990aca0c34620808f0145057e15d815e832309b40c8447b8a5211ea0b5c52902d5143603389c481930f2406440cd88fe0332153c2a724e901660cb8058870719c41c141238c7a048a252c613094913f6036857e87fb175c1fe420b878e14320a6c4fd029900fe105803e82e714840b9414380da050a2acc6cd061615542ac4137826e1dc2026c2ef004e01321a0c433077a10cc1a085930155154e2b286d10aa519260ae83ac8b9b091459845938b26159c20084050806114462084950866032c0a8851b0c062ccc45591af07a6438487f88b121f5164e2c986d10b99164e21985cd0aca154e54d8c410aa6032c2c984c08b9b173432446538b0a44da2e6c6030b821734875901f06562ada2e6c0c70fa9133608f830d117e1b343188753023e02d42af85cd09990d0608f830d1b6e047c1868649023e10cc1a086278ace13863138402868301ac08f830d09c20d0436686530cae43bc79b85852269194e8758f330b0a44ba301d133071b195c89c4341823e0c2c29d806b061a191c32987d5004e197411d838d1b96195c4b18f371846180c2d483411f19197629d82e90cae339479b465380d643ac799901f251644c2326c2011fa919265078fc68c8f081c87d46279882189a321c4cd09810ef604f83bc8c77009c65246339e1e00847d146318e864884985462f9e22161482546299bde3c22313c4c101961332312c6251df6009c78346258042008c7ce44e1911a274c9248a1c877b34b43b8855f251a130427083bd011112c62588d9c8293077c0a4462185a2442a157c2af0af117de03a85f68c3b441410c90f68c330a1c87a815d22250326064851f22ad15662af85588c1b019c301460b884a09d2304c0671ee10abe0f982ae8c0b01947c141b7836e09d2301c7d71166119c903885c8c0330c487e45ff9f763efc0d68f9a8bf7019c59a45f9912a47645cb84f707aa0f4c2fe85e90b0613445594463a2160024883430788c60c1a2fbc3c123cd17d608e8f9a8bdf45d41bd903c876f3ca41d68f3080b30a1c369809f08360edc2968529011201643628e970ee117b62cf87248bc711746de43b5802626d435383b50c362a722efc01b0205172e20d8b568b8b1b3c54145c38d9628622c5c7d70b1516e6036806919610cf636985d50ce6002c003834308b60cf428880e9248516d636986730fc916b621482228b4f447c32c91048b471bd410a4479885e198219ec6d308f211fc2ea85a300160cf22d1c5d5083a287c1ab85a18c3a2fda2cdcf6d08de3f9a1f1c06500d23da21bfc48106e60dfa067c01b09022ef454980cf07c5104e20983de8b2715844aa85108b23019c8f4457f80ce3dca292c06b063105a6364873910a102ae83280ab11de149426f90710afe1364696841b00ce15ac0b48f728aff027c8334525a09a15fc47780ab20ca137c7fc86cf1506016c696841b04be3c4c2b5816920da008c7b9852500ce2cba2bfc8ef00aa137a0d9c02318c902ae055906082bf1b3c0af873904a60dac0d940ab828e02aa0d0c51b039902ae0d088ef01564134831857f0b1f311c51387390ad61d4c05a458b91662172055d04d034223bc832858b20c611447fc857f015619b465d8fa481571e8c234873902be1d4c11e8253027e02bc20281cd0a3602aa2c5c8ef20c6090e36782428b130a446fc4587804201ac632458585a20c622c0c259143a109494089b48aff417c683906c8343419c0d090608ae3212459841a1834223bc826814720be418c2b282cf08021f7420288970aa6273483641a191de41842b890650342137a2a7c5690a9d06861e386d1243a0c342b288bf087206843538c4120ee0b3c78a80a3199615ee28d819a8ae30f1c368921d20ae10e45c790508583213443582c0832b09640ca456380421a2a269c2ef004e337a25fc4bf09a5157603580210759156605a841f04e9154e2b28a268aa300ac8d2443982ba0c321bbc51d06ed105e0028102876f105c0a9430580d60eb215ec567060909d613a840084bf1ce43648d2d03da1d4c234856b04a606cc10781cc83db1dc4696861b08362ba433584e103d906ce28280af141208ea055c6c90fca1ce45c980ab0a760b2421c8c4c82bf08dc31b87390562057a06ec01504be26d41db929f076a037415e40958366025405786c30c6d0176204805c8a9f1b441e3811d05f613bc39686550c2e1d942f1454b88120f4a0c8c24f0cce06444dc444b839a0b746cf43058d9a0474182844a84eb09d41ff454385a614fe29380968a07146c6b8430d8da20c32247c3c518790cf63698493091e14b42948673067a2fda0a8c567023a144a028c151169e0142280c6170e5913ce39388670e5113a61678a22810f184c043446188c2071a273c337154909d62aa827489cb18843d744dfa0d6196483141f183e20ffa0fec4890f8505960fe8164867f1b4428b833f09dd136669687710a76125451044d38ace0474018440f8a5e4792155c6d10556172428b43fd823e3034603418b89c213ac0c543bd8a5a191c07483de87670cac16240cd8ce2033446386a086eb109c1ef40c589be031215cc4af06e9064e00d80730d6905ae20680b508b2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c202bc1ad00ae1f520d6c18500a612d46f8855f0241015e02b815180a6106c13a405782a2015c0298657227243fc88c90ef065601b42e081811f1a006413682cd1e6e28a41a0418190ba22bc459882910d215120a8c0570cae44e4852911921de0cac2e082cf07ba1f743588bc281c7038c02f405782a22d04029815107864a8c369830b03b2015c90e86571e6e4464011806d0869015e00a8c1f049a015c008415182a2195c79b90a5223243bc167806d194e1da20a8c60b00a706bc0c08053035a054414441af83ea0a24029419f80c63dca0ccc2d3222d0606182805282cb2f2418b81ae80a7014c0b283bd00a505962628401080612cc0e94159867a287a065c0630b09023e33887e480b312b490f405380b243ac029805903ea33aa02cc08f1f86023c8508053011e032c003805902a2407a02cc0590c4e40f2065c08f0196014c0ac8007000a084c013813303ea4664265908d0bae0a840c386510d9a09dc8ca84b316ca05d43e980ad00c63e5a0acc053011e032c0ac84f5000e0664835415980a6001c00280cb0426023c0ac8199211d056617780691776134c29d82d106161b348cb40cb811e016488a408f811e014c32b80ca82a70b443bc8180819707d47e3408f80a6023c0fa8d56811f014c065808f03ea1f540a8c007000a159c1bd8c41154e49d432884b3054e175c0b2840c8197023c02981f5000e01641f48657207e05641bd8c4124ea032c321408f80a6023c0a881530cae07d400384cb20de066626681878542175c18587e50a2e157c22181f082a707d41c6415180a607d402c8152819714242018c410195023e0fa8007000a0164109815280f71b4432a405380a601ec04790ea813f06ec333408f811e43840ae87490fca1b44675408f861a33aa03dc07b1f8601ec04785f5013d01ee03d90a100f6023c02984f102a2002c602815d04022e9a0a8c07b061a355a03dc08f00a601ec278818702a2002c08e81991a2640cc167806906560574160904519c219c4785820b04ee1f94264850f08b105461e18011203e159c62092750966113c1898150830f023c029807b030e002c08e819f02ba0af436887e50ce2407215ec657208e080645f867108a612cc13b419f823a40520ccc11d023e002c7ff903500d205748248671041609dc3f2840109661b3422984230c5d061e1e1830d158600441c682070cae41bc1959023154e49d415e8405089e44d40a882d10a3632d4160408f811e3f0c029807b06ae014c047809f0016061c0ae86571fda19c43f28277117e143c2598382830f023c100409f861a195c7e3408f80a601ec02c8187011e428484b819f02ba027c36887f70fc9027e0ae811f18ee009c03481e10656326404f81990b52437c0e587871ef5067e1e1830d00220184382832b013e4292047c07b00a6061c047831b023e132c835408f80f6014c0c3819f0636057428985650da22a6c3f2844d0ce2023c2884513823e132c270c65720dd132e0138069065613a218dc027078600440308b42833f01ec029831b023e067c1abc56509962a6a0cfc5c721fe067c830431b87860c3456180110b8e018404f90fe830f061c853811f063645cc847815d00d20b3c8c984d30ce2466436887e4863744040ae831b0da21f94338912c8637047c18d865721250c6e01380691685061e186860281b30cac506409f804e36ea029c0592136138403d8053013e047402c901900b20c6c4ed811f015616e41ab8403092a009c06c80030516211c0c3823689c30164186821c897f463432b918a843b44540a9c6572231014e25f811d00b240643ed807b097e02ac02c83570802100c24a809f0016426c7de840509c2009c0a980d90fa62fe4145884d08ba08dc11e805310fa08721abc0590a7615941ab44e180d23ef225fc7db015601641e1801100c212fc27083e90ace14e225fc30d00b20d5c29d830b0806310436680cb0a26146c18d909b06ae14ec2008405004e318c3e9889707a644f45b2916886af0c6c5dd90e505de44620a9d1670cae45aa03dc5b506ae0164186831b07860044369830b0da60dec0a9805907d201ec25f853982b2195c81e44bfa60e146c2aa815300b212fc15d8538897f009c87a8f831942444a0a9c6ed02a60d5e02c861882a71bb402c830d0fb6054c18dcfe103cb195c7f1415381561b4c185855f0a7601641f4831b03ca12541ff841f02a50c6e0ac86570bdd054e1ab815283b30c6c0ec44499e96195c7a44439845e2a141184435a1fe192489543b780ce3d9a04fc09f0aa50e96033806b1ed105962d281648683085c6348f8d0592006416287db065641ba18bc31717ca0b8202cc43300b20c1604c88bf25da0a240fa81ad097e49d20d6d2ed049e08dc1c3888d0529037600c87da8133299404c40a388ce0a6204cc3c3002a0374008405986820264219805901460c1487086d302ba06b41d6430580d63eda0d6c2870b0206b431240a381320a1c874409981320a1c2c0843300b206b41f4901d014602ac80a806d035a0a1c2c0901d0da610e40ae83ad0c66195c0d6901e81471b4c278811f0bfe40542ae8f0481330a1c2c0843300b21b4c04c80a30156427c84b806d08ca05741d28c9518c63292051c6d3023e427c21a8fa9060a425a04cc8bf0866016404c85651536100462080c50146357c29c40998132) (ReplayFast.packedGroup 6 0x4262037d0af21663c6454f8faa80a30ca40e9805100de42bc8598f1903e23eaa037c115214e3c5c0f88fa880a3425415080750652074c2198185022a429c78b90970b76138c28f8b97003e0aa446288c100fa247c402806f200205bc0968b0300a2428c388858f214901be1e1806f094a1772150d0950652074c08a90a71e2e16ec15090010046319403385df1ee90a8608d82a109b1074e0e9909b161a426416f8341936a0654091828085bf425416f8339961a426478b9097213a147c1a08cb702de195c407812f214a2c0c1648c471b42428a16fcb0d213201e405384150ee2121c25981230169029e19c839b05be029a1b7c4150806156c2b680b483a7074c84d8329096a100c29d83ff080a165c1b8889d0cae0dbc86c4371896a100c1ff85970cae42ec1b7ccdb06af016405a4343a13a227484b4087878a01d40f9806f07ae021a1a0d0010cae11448524329961a4262153c0e5018614dc53641d3a136074c58682a7040a4262153c11b213212d420a80b90806022c1b7857883a72c342fb9099096a0ffc15381d282f305e402f431b878e04749694317890a0f6a189c06b076d0c3608f85d7067d0c2e31e861b0c4600c2182c65110d624841638dc90ea9068e39e81a283171aa424f80cd0316130a06ac06301a90bbe67e82990da90b36085800704b211a42d541b588d2112a0b3d09700664272024c56905f62c1402482c080df06d4037801e809301240b3406f83e601bc60e87b706b2028419b838101d90b063688569085508d64e9831503630964335418f851608d20b1c2fb03622c140b182ad0092063c0f9829482c70bec582804902c50af62b484ee854f31fc04542a38da20bec2b48370854301ac0338fa9104a3dd20b5c47f0ce21b4c1a1832902d6001431f847a81fb006c079c481037203cc07e91e506f2167415c420b8656082a14cc64508521cfc09f418383e6060c0188299096e15ca14cc1f30106022c2228162852f0bec0b4427f823e175c20e42778a422a5213ac4b709a909c6003800b077e1ad2105c5bf07d506de13f81b683d319c403b82b90816115a0dbc2b908a9061e77e80270c5105763eb88cb1166106c69687710a761254105408983b2040c00d815d022a02240c384d92271022608a81d902ba10cc2e580ab036e0c3c081801b08360ffc24a8d2d0a76105c0cb8053030e28542d481ed01123f1c239888d074e3a5c2cc859509560f7c12b82a30d2a049c0f4420780ce13620aec433022a07642e580ab036e34b429d815d040e2e7c1374207822a07643b88495083634b429d820103b2040c00d8d2d0ee2125429d81151f92081c0338f8e840f006c20b8197254a28542d4820684cf258c19b4207a04a07cc151420180d6081a0aec2cf03b2045421987dd119622cc4848cbd040202ac20d81971a5a1dc463f853b092a13ec27b85a90a3607b41ef845d02ba10ea103c0210fae3704459820684a74c0466f424d80d616120dbc1d9022a10cc07182cf0fba232c4598cbd0156106c0cb8d2d0ee231fc29d8495036e082e27b82078876146c22e83de8403148436d8dea83db105c0cb81ed04ae094c09381c5038e333c0f4c1e90edd07d61958cbe83e316ec2c341dd999a04520ecc115199a191a0dbc0671ddd0456029909d022a03dc08187710836006c24a80531f0a019c167843301c63cbc1e183090fba3efc459843f087616a422e83df0a360a5c0cd901a822b10cc08a40f781ee014c84e40f781ee065c0db80f7086602ac02981d91f7e20947c28053223e10cc0718f2f03ba448c02a85c50f46336c80d85e5224a039c3d980230b820cac65186b10b2107760298df283b3014c21980e31e5e01b418441b781ee065c029911d0866038c79780f7015601b41848fbf104a3e142358771092a10ec16781b681ef10cc07b411580a6038c0ce909d1e5e076488f82cf0fba1c8432b889711e2126408a912283b3014c84e83c3223a447c1678657224611445558c472036163c24c81dc81ef038c0ce8053015601b479780f71f0a119c029911f192a008c80d865708a2448a07bc053213a01b41e182cf0fba22cc133911d223e195c89180551556406c89280f7053106de8da876881c7038c35389d30e3a06520d7c07500a630dc20180ef03f215e20adc32b07dd038e0ad86a7084a26d407189d2833b014c87b4129833a04a41d9415b80a61a9c21289b50bce274c12c8a1d02b60ed45aa4057827a4002029c05300ae159c20184b90795015e02b856500a6336c1e5418780ce3e320aec0671f1503860338f7e817b038405e40e384b2287428380e282a32064272840281bb4b94400930680af054402b90eb00ae407c0c3805702ba06bc87d88bf0c62065488a9131225e3ccc177802313fa019c7c480dd21420b3c29f41af917e18c40ca8187222a41ac898912f1e6601b4177802313f905760c3805721f644c40d7911520d601b40ae91330656486443591b5194e2ccc35d8f3282bb014c15d81b702ba449a02bc15100ad06ee3cc869e830f22fc0298df100b20fda02bc7d519d6015c0c388bf035e18c40ca81bb01ba4bb417481d90cae446479b91351f1a008c28641d9a1ea43f47948f7f05a6008c0338cde8377081c32b90a51e6e44d41688b65101a34120d7c11f0ab2014a0c3c11f00a609c4328818680af015c27041ad8ce2)) (q (ReplayFast.packedGroup 6 0x27c01680c306ba010c887906321c616fc1678a0723ba0336056910a8187030c02540c9829a0412061cb0d013e00b432c90eb226641ac1678a070c8202f6056912e813f01143a7404b8cb2447a022c6590089010e02890c08083027c334403f82c601ba016c02d2212012c23487a3005a01dc01f8671091e010402180c3021a0e6c24f847f019a08142d487b3043610a439e83df0cd6053411e872b05d208cc07681df017a40ac0789154817b0bc4586403f961a012c01683c5007e447c0648a0b00de02f40a2cb5d21f503260dc803f0096007c0618a1d04b2274c5888b3900be08643638669008e032403b81f6819301dc07781f9016900fe02585f700de20943d181b9007e07d415c81a2809700b40259108818706e4021810d003d02f68158f3f15b64502025c02d008b196c898403f84160812016c0bf0f4600b4234803f008301dc1e28671262a120c3c3848f04221a8c3b1804103ae02f40de403f8cb202fc3d183c5005a282c037882500a2441401f80450b5217443d9814f0186012c8a5914307c2451a025c7dd162e43ca01fc051220a11a40bd87a30e0612bc52f81450a6e0394061803f1e76409c89d80c902de0a9a01fc03f0fba232c44b90f30a3e13dc27c83d507a631642c185fd0bd213443dc86b30096305407588f6829f06d445a8d5e828b06d45ac8dd6815b146c0da40458f4601dc0dc845b08aa1944056847d008a06fc14881f9029e1ecc1198144817f196412a402d805a196402881b900ee010c086801f040a10a4105839b08fe16a41ef851b0a5e167c06184ab047a28ec882404380ee06e40f98195017e2ce402140bfa33a06e400f806f0306081467e84410852082c20986d4805b19643388761050601440dc80bf02f200b413e8b3903da287412c89d30526298411a821900be0bf40bf86c70c5619a433385370186039402382470e360d245f08a5713ce2f5c5ef8bdb17aa1ee4303858d0a16136c2f88c12846b274c1748b110cae326c8a441798cb219c43b0828300ee06e400f823504ce12dc257844d02f206543d181f501d61ecc2ba82371abe18b406180e517c22f6c3568bbe84cf007c12a87a30345095632b910c846b01dc0f9919d032a11340c1410d821a086415c807708b617440f44219943a0a4c4e98259085e08d4335873d05f9043612c89d300be2874149827d00ee4c2408680eb09ce0eac15c847905f90436249845680bf1914216810d1206017a105c1f505dd081615c8077011611c422b41f7889a03ac0ca41ed93a6096450e8235062a10b46e941a38ce207d403b808b0f66068c0f6845483eb191439e8429027d07b662f80b51abe109c5da41a38ce20f640d1847082f301dc226819503ee03ac188404380ee287412c8179186e115c1c5804304aa0e44335417985722bbc2178178830701bc65586450305053e52a80b50e7a199a078c02b0a92053a022c0f1008a08da0cac1c7037e0d6413340f5838e0b8c0df40c180ee03d407780c108a9059e0f98075053630720afc4b1083634b40adc13f0b320e9a0a8c403011615e2028c05700a1052608e82a282471044339837f06790146194812300a2038c09bc1950d4e0fc412389d28247425419c83290246052402881150866106c69687710b9614ec30d84a9092a02ac09b84c10626285433284910b521ce40f64123865205440a4805121360fc409185cf213a3c5c7d4904d0696428a091c079056a056c669812282b7007c27190968247016410a8123084204fa0a8c1490652014420b841b07fe426c20a80a701f6192c2438123074d0526000832900a20ec40558149215e42b42de81512152147c3e24151a15e0ec405585cb2159052602883290762000405581511e2e426c65e806d0fae008c80080551aad000684a832900a2056c78b83b102a201d484b816709c6007c1d8909b078600045558d568003425c28f909f196e119440d8657079a324447490a5000214ec2d4845119b6311c1f28c4120020ba41dd816f0291057623481b50a06057a0adcf17065201441d8815102b6065c4128f7500ce057423980232001056e1d8909a80df07cc17d82d512d20d4a02bcb0d00ad0146586805100af014c84c4051a12a0ca402b80e300a2429c05c909d212e08641d7851f02b63dd2028c0512099015e194805100ae07d485790b31e3201bc7d5904f004242b403485bf0fae232c5d58b970a3642a48f28f77067603ec80141f580ae0ca4028820513f602ac0a882df01560aa40948f1d03ea12841ee820a855302ac7d7806d18ca07d431d82a91f650b7e7928fb50a2a4342102c205213904a6034832b0b7e008469f87d30fa2232c435882902522eaa154c0551f31082e79180551e05081602b832900a2429c82685bf06563c5c105820505be008431d8fad1f322e5c02a88c505523eca16fc7d711962e5c84b4205840a3c5a105c0691f510816102820b004218ec07d8f988417082c7ba4057a12a0ca41a1805702a304548644057a14e01441a182df065202ac4fd85e501ce054402b909686870ca416f84b507fe37c4202853b06850b7e19482df022a0e7486442df80a2429c194839d13f60b7a0a8c0ab065601540a88ca30f42429216fc0ab0656281c69685cb0a76433460c825f219d0aa648f8b3e854330940e6879a83a7008406a4051961a074c028843301c6) (q (ReplayFast.packedGroup 6 0xb4428e87dd1196225c484808709f22f141ea90170b6215041834091830a1d1485e8e911d1a101c3678a8322c600248bb82d10a3a1f742fc88cb121221ac32740098cde00243c6814480df0034016806f01561d3c88185bd21320244412817921e502468838f8108d633fc3ba851b1166011c31087dc80df0034016800100be02448819099220e442c168806f21e61474390406fa132442c16888250bee0a0c3b08f8100de03941b08c9b00ce469480b813b14ad0246021809101431e8c03a858908d21ce402380af024e0dac3c7835f028a07143b2814e812317dc03a806f01221e8c2c484690e7202bc093836b06be07143b280a080bf1d3c006c02d00022c34090805f001a02ac02287a30d9e2a0c05e865921f62e84897400d824200040068044829b0cc40938505125d00363678a830f4619bc2c48469001a049c05787910ee601bc0a681630cb243ec80f8adf1e65058e32c912e829b16a40048739010a146c0a682c909f221cc4df40bd8b860cd43c885c306aa021202fc121017a2c340168162801b2ce43d186cf0cde11a412c89d31622049c05782190f22017c00680b482c700043678a830cb22d748b341458a3616242348085024e0b2496d87dd0b522bda090cb0d005a011409080ab0e16196409a8f3300b62c4487d813d203d04d601286ef07e607aa090c1210bee02ca090c70b0cb2449c7998025028a03364128f89073217ea043c2fb03e60b54156853b1a0207cc0438c1c817b05b4016c02d220a012c016c329005a000405e90e30ce601dc87980bb07e2442a05ec28f065200b405940bb85a21f7439940b38cb20512043c969024d00b60008673013e1b3c67e4001810e0fa40598001005a187487340b3805a065c043c5a7000302f4059802d0002021c01989ff0156038c066873b202a43d4794806d0365000605e80b3005a00cc04380e300024384019811b019a44043d18cdb01c6003c80a90f51e5216ec167802318ca1624623846901c202bc0eb80bb0cea2c543ee88cb0c0102ee003800b051a084405d40cd8066191a000c001216d021e0598087005a00cc05e864680a3014485b40bd8166065c01640b3805a00cc05990f3005a00cc0bb40b3865202cc09080bd2212440c87182cf0b76195c88687dd119649b461880cc81ff011c88540bd865202cc0b18121016600b438589390a921964137803d00b63cca059c02d006603fc05e8329005a0dfc8f280b30a36048409a906321c644241ae85bf1756190432b91d905a244341828739221504d6147865b0cb241ac89885bf06562eac32091d905a20c1439c912e8167088c8f2859d0a6a09d411191e50b3a002c10782b901660f5a05ec02d006603fc0c180bd1f1219647c040bd805a048400383bf050602f4073813520c61d84884835d0b7e2fa42f086170c2a2fac3588be6826b0ca40168121000e0efc14180bd01ce011432c906b224e04942df832b00ca2fa409a85230bc2407c897856f0c2e0bec4e840bd805a00cc07f8329005a048404f8185000e0efc0c1802d017a1d8488382cf0fba321448482e902d209dc88540bd8cb2364c16787dd11962d245b380bc821b043488640f18cae196c884403f807e03c20ded0e7022a44420d1d189022a456a0cac51b008d063602d8f2a830743ac32c90e282ff01b430241678cb63e32090c2cb221d03fe0bb90f281ef19647c440df8cb643fa02ac0df03e6015206fc23b06220e2402a40a1808e05346af405580ea0e3c0768693046d011e3d1858908d207340574039804605bc114402d805a00e4023911f21ce03dc888887900aa336c25a81211be1011e016803921ce04540239110807f04543424039809e00b4050803f01be015407180ab00720ccc67990e51e4e06cc809403980aa02ac66682cf007243d407f9100807f00b403a921101be00fc05080e3009e059c87290f11e4e404c2dd802318ca019c7be882521c2147c5cb88c10b1e20143c290ec82cf00b405080e300ea484406f803f06c2013c66682cf00724054794816f0b1e04660728537093229b201cc2cf01c6209401c8d2d0a7604640b38b9904dd059e79c8f8f004605460338b4282333dc4103902480730b3c07183611e5a40640b780e31e5a12c420d8d2d04be162429d80e5222e046453481db007226a206fc02d0142013c06f88a68217195c87540df81120872050c02d00ee12d46f883ff01421bf4068802d096a0ffc2028df10a7622743b88646814300b4023c047010f336c25a83ff1be2165c1ab404f80a24282023cdf1096a0ffc2cb8077037206bc3f98047009e054418885770142037c2e881be809f12d41ff8df106de021a016c10b220a042c0168043221e440c87185bb02f243cc4128f81009e02ac1ae80d916a24782027c02d0216440c0b3804321c6443c2dd817921e620947c08067059e013c80b85f71e56066c28d852108d2112c8854179859e06320b3c74f021700b408580ab02ce4274888912521ce036443591b501a6447a0b3c10b005a02ac586816385961c2c0b1886b01b20a3a0b1c06d236a47643e983f51665043632c91308217012c0168045009e2c3408285490e160b2c32c826f173e43aa082c659203d03c667b9182809f1e8c03a81f300de0bec582803f05aa0944027856f01de12ec26e85dd06c6059a061c10b00262b2a016c0c3220a) (ReplayFast.packedGroup 6 0x84656404d809a07bc876404da1c23edc02990e7026e01647938021009a417c15a84b3021643bc62380b4809b01a41ca4037803e017c872805301723c9c7db90e721d6128420d8d2d0a76080200fc01f006e4264003800b00a6138c0cb8050806f007c00780371f76021c8798033220a047c08e9063202e44241678069009a009c63181e1234a44343e788b304c21d445559205104e02da043cfbb010e440c035800f017a441408f811d20c6405c88482cf009a009c63181e1221a1f3c8d288b3155648144138261016f1d8405b8d42817b01ac88480bd05ae06aa05ec5150319021e21987510e9d00de003800b00a6138c0cb90f71f7200dc0718086806f002c029800709c607bc87e82d10c9643fc87b87dd119600dc830811b0afa02b69799014806f002c029800709c607bc87e80690b0a04dc794401f809e007c01b8fbb22060274050c06b1686009c80b8b110e9d027616785251e5500de02981bd01c600dc043cccd010e3ee418790f4806f014c69687710c3600dc7de808904be124426040379a5a14ec1678053037a038c1e187dd006e232c79684f71bd6022428d81b51e6900de184806100d6018c008801b1f05007e01b8fbb003e43cc16783f12216149c3ee889712120f541e986e308ba1014397843720c601a42c281b11e55007e01b8fbb03fe3e04031805b07e2007c795403780a6017c01b8fbf199a3ee201bc05f00a619cc167813703aa016404380e50a6e12641848063013a08542d18c4708420d844468c4914da045c01b89f8813b014c7c28ccd1efd02460318f84810f014c7948ccd1e5d017e20a80530ce633f420b841b1a5a03ec36780a702b5007e2c2910a80130a3c00080090dda2c3400f811f0156017c0368571023a041200fc001007e002458686ed003e02ac02f806d000215c4050405f8002017c004401f807e00245868001050e021c0008091020a00ac1e3809d003e282c05e409d8cb2033489340878002017e376870a803f000493980750bb24b94368801f167205340e280dd199e24b43b787190df500260048b0d010e0b2c000811f015604741958a0d10d6017c3854087807e2c3400480010da208b433880870596027408e8105005605dc06082cf0fba196444b8909224e0b345458f33225e02b42a54087807e00043688009045a19c408e811f161a03f4043810500560274060c0d910d619645b18f88813b047c02984de810f03f4838912d1f1e4094167806504d21542004c009007e0304015808700b61c2c00083c714161b440bb86590139021e00083c70012282c586803f0f46021c13e865921f6449c7c4862b073211bc13d912e8183000401f80a1820a0246024831b0a9e01249394009961a00fc0048091017902763068f888123196400084330122209480f8f8900560542004c0a10e162c3401f80010f46021c04e803f001202f632c8f3321f60b3c3ee889715d6152c0ca912e801304cc000882505060d8432c8009073202f4799408780ee1b4404340bd82de0b3c0728a56814300fc00080a101224062050c1b900920412048c54f058249ca043c671067e17240f487b30c8a155c2f682aa80df014c3a7405f80da46d40698849203d015633883c710b1010e1c980b4807f0004029810d005b014c0784009878e1b3432a80770a5a0a648f2805b0572002422a80c1099e187c2384009888e0dd420640018012000401683c31556000400483b1007e0004016800907862aac021805500020024016805f07620aec4ed8d07097d01560008009005a0f0c55580550086002402fc089114d0156021800100120ec401682bb21ea439488b82d10fba232c12d8d2c80870004004802d07862aac6db402d801200041d8802d037900f68b28115227d00b601e802d00be43a2016c02d21f200f60168001001200f468d804300660ec402780e31e52311c0be8033202a4384167816f0232311c29981b48087010c0008009076200f402780e300aa119468d805f20263c9c664816f112e2b3c407815d21d9017e0278ccd001101561d88ccd21c9010e021803d001200041d8804f005a438423487a30b1202bc0718f291a36405401182cf16861f74030806d01c2232c05581d7024e02840e285a90c01010e016800900020ec487a403d801200b46db803d03b2229a01ec00100120ec410e402d8012065c00484b1005a336c1a380b4805b000400483b101c62094258858908361dc4243815f1d2e19a418e802d046603ac06b402d896208dc58f823b1a5a475420b871d01da015418040098b4e060c004800f000200b401e910900862aac12a404380120ca4016803d220600cc879805f059e1f7446588b30085017e1948009005a00f4884803321e6000405581ab02360b3c32b910d00b607d402f8f2b06c20394885816f0a4214d4536403d806605dc0078001007a2aac022403d801e0114911803d0cb21a6c02d81351e6500f602280ab1272152432c805b00be3ccc897803d1bd5017e3d180070b120a6423481890e7202bc093842706d602d41af85d303f20702021c0070eea16f42f1400980124414004804a801b126c44f40098012438c1478009800200b400480ab00de0034043805f0d9e1e8c541804321e602f45d0910a810f00b40069102801301bc33b800d005a00043a280910086017c38186cf1506079c87980092216)))) (q (q (ReplayFast.packedGroup 6 0x3e1a02ac2d1005202e406380f6806b02e401482cf1f16031c8944025819a007c1f480a100f2015401a818b0ffe007c050805507d201e401a818b019a1c7c16880251f921de405382831ed204e48d283490d0e2f7c0408171022227b2066c01f07d2028403c8055006a062c066911d003e028402a803507d201e40c580cd22420b4420c80a705063e1421880f9069227b45ef81710221033600f83e9014201e402a80350316033416880d101a6029c7c340d380c60c62068c0cd003e028402a80a7003e009416880c7006a01347c740cd803e0fa4050807900aa00d40c580cd0cb24642066c055019a029c32c8f94819b00940318269166900d603c86730bb610dc1cd8481019a3f147e08f6902720b44291803506421dcc32d86cf1f8d014603181d319be01448d340cd80f2176c1cd843708ba120432c80b080ab01540668f2f01a2064c79a8f31009a3ce2068c0290cb2034400187d1108e21a43c58f6081a3018c77940cd80f2176c21b839b09023cd477c8f311dde0b4401480c780c62e0a050c0a1018b0a3c00f40c18cb23d22050c0a1017f280400f40bd859e04948d240b78a3a152a058d127187e3e22050c01f166e051c00f409d803e02265508b3080ab196477f401f803e013a01bc8010a2d007e01b90e3006e007c7dd403d8aae0ada01dc2cf19be46948d3819b02560bb4175834f047e17cc2a6401f807600dc00f80a1220500ee01b801f013a440a00fc03d006e007c044803b075e330c08e835d20c601a416780c7058900ee01d808900aa007c01b8089016e047c01b801f007a00ec04480b70bae01cc058874f010b257429582bd0dfe0adc0ba82571222075c16e8084816f0b3c1ae9063058a01a405b40b18a5a4792044c03d006e02241d7805b0179022601d803d006e022403980b10ce21e1c2d490f3220a0b3c28f8b970cfe230440787d9235e04bc0e78a351e5502c688290f30d1a147c465889709f20f4c1ea85a9080a117415291091bae02fa044c01b09020f9c882851b059e088c20787dd119613dc27c853b0b520de40628d5f0e9d00ee00f8037007a0224058803b0ce2120c60390628077443c01d8cc320c500ee06080732216418c87985d7023e0b4401d8321038a441c0e485271516122c098403b8a4e00ea060d063017312042eb83fd06b60de2058c037007a029c0608037007a02c433884830f0e16a48858173220902c600f8037007a0224053910f2216418c87980b900e600dc00f82d121e6441407285370a3a00ec19091070ef2117c62b85a91222071201dc2d1237e14c44358779101a225410689cd025e00ec7a740a7803616b406d81c323c9022600f8037007a443c62e8069014e02241d7811d01620ecc063c86b0fa6009c80b40b790d6338479540a7806e007c01e80a7016e03061d780bda1e602e60199104816f007c01b8c5d0111029e88791e50a36169c3108640811301a47958563221500f601b8f81007a00dc0448a1d13a60e1c12c9109052a0ac431b8254811300dc01e806313a60ba450e801f22160b446478cdf04c21d840138671202e46740848351037500f601b803d1f01013616887dd121209da01ec037003e3cac03185852216442432b910d091e05a43b08cd0806f00dc7db803700a600f402680e31e4e43940f890e6809b016401b90eb0cae43bc623832d06d100f601b801f21e100de00f803d014e00dc666804c806f02dc7f98fe1011201347ea825f006d02de0268ccd009a02dc01b858f0112079201bc0371fae3f4c16885bb0fba232c61840b79fb63f9401b825f0111029e02980a7199a3efa053c0531f7e3ee40298415082e106c69680fb014e04fc29d8599074e097c38e8239047a076c7e2403d803e02f401e80b7017200840608115011201ac1268ce10fae21344358aad0e8e146c1648d9f03e2465a060c053199a460a05cc0e303ba3d5a05bc03d017a007c06080b9016e2a7c08a40b7803e02f401e80b70182014c0718ccd0cae461c2288c47207605f4167816f0b1e4614072853719cd030607180b901820454044806b094216ec68384511442031c29d8a271e1903060298ccd1ea902e60298ccd034500f605e80e3016e014c00f803d01723d248b981f122cd02e605b80bd00a600f4071801f0172030454f8053007a038c32b916b08a2311c234903102fa0b3c0b780d117320332068d16901ca14dc2908a6c819b289c628844a818300842e6916c81733d1c7a6808900d616ec38180b918c902f605b8053003e0d04060911f00a60d0402c819d224a3cbc05e8f85059e0c243ee80690cae24248339123188e0b94338911d1516033489040bd80a6016403186572246161405e9120818302dc00f80c1199a43ea060cccd1e5203047bf910100b20b3c09487dd20c2191c4848c4705ca19c487c827721fa0336513856b01690306794805900c6161487e865721fe02f60688a268173061c2288f4a816f014c00f80b701c634b43b881030a76125400d81bd017202240358a2104be194c79c40b99e5a3e0c01082cf00c6094c06a40b780a6105420b841b1a5a1dc407d80a7027e12cc2cc857708e2097c5da4087803618d202fc01b0771014611e818e809b014c08a8fde806f014c696877109221daa00fc01f21c6007c01b8fb7009a038c79390e521c2014c87383c300a243a455588a680a3) (q (ReplayFast.packedGroup 6 0x468a01bc09b01ca047c0298007006e03cc073835d0ec20a0c5e640d7823e014c83140d580a6033487940d3815a034602990e3019b085c00440bb800e02ec08e8088818f125c00040bb89fe085c05680530012405a056c21700010236003800b04e2023435a408b8512002203fc07f00010226144800080e3014c1e181af01160ffc20184ed055d00960298001004a01fc029800104860aec1e180cd00e24bb404483970e461d4c246407580a63d6477a8f5d01763d8a012c0530002090c15d866f00ea032c3518791004901d602980010786487415d8165048603341398279018a2d049768089252e0a24174839700ea26e4202838b035e03ac5528321015a0b1c435889509320f4a056c2c710d6476487b8499015a43fa062c11b0133014c0008279018a031c11c824b0131033e00083c7019103361e0849701932aac01f40bf87420e2417340378136048c01b40b9803a026c543824f050e22b45358285097a0b8418b86c7016b2bd4333409b892e14b404d40a587660cac5a9409b836a00fa04ac321038a071c0e481df02560afc01c408d8ce211fc1b9808d016a10a4064408f8a3e026a035ca0b078e01aa012c24f25da009494b403380260a2406680330026007400c8095049e4bb494b80b9021208ac05f8351108a199c374841f0de6023c05240959f76004c06680330ffa11a4127809505f208e2066c6d7011102e60098273044a08dc92482388113004c12780890471026617380d68113004c11b8387052a09cc253407f800e0a22019c013092e00ca020c0670b1500ce4408fd70e3e3f740298fe90066004c1e184511f423f3c09e8fa700e23dbc04c804108d23c040bd80230a3e14dc0b78cb71366203c3eb807f0259021613681488087175c03c811f01120e6c05c8042806f19cc04280cf006d032e1258bef045501c6038885a818f0bcc06340c988fe14a41ef40c785ee078a062c05300d709b4000403580d6009c01a40c18da24c1201ec03d069901de03b85d70a2e14a40db40bf85b20974115401b8ac2006a05ec51b079d02ee28e80b780ce322a059cf8100ca418a058cf8508ce4442054c3c50051012e7bf806520c100de369816b067a00dc0ab4043803a01e42eb8043050a24b402581c4814f0c8c7c540a18c12406204ec0e121e9022600e83b8810b0014003821281031bd423b8281020101ee1e3807a80e719c402640699a9a3e6a02fcf7f00c63ee202ec07508c101560bf84fd20c901461d280511f79010e11888ad08720acc0e2401b8036010a025c01d098d007e025801e80930474024404d80f20c32025c069033d00260048012807f00fc00940418226004a01dc217002500060008012806b46ec6a1401f87c63e92009c01f00262c32014c6710ca9004e05f8013018900961a880408027004c00f804d0111004e014801f004a00d404e83e900c6004c07b4035806a009400f809d00c619647c4803b223d00d600f803502ed004e0098cc300e64c543c384830b92130c08789ca805303140148025003e027403483e90096330c26f404b80c603da014c04b006a009400f90e700ba438405480290fae22cc02f80552299017e3eb8b8721c9017687390e100660ebc87480291b1a3df202ac49d034a09aa026c06b0e15012e01a801f0166012a01dc033075d00de2ea81590b4211ea01ac05b004b007c14780bf003e00d401280370142007c01d805500ba1254026801f0cb2028408f83e900f2175c1928455008a3ccc338808508ba02c202ec01f0142009401b8659007600a402686cd023e175c4ae85191e6643ec28d853b1131015618f870a8077047c13f805f0cb23e4c0318088806f007c01a801f006e00ec385405180c63e0a01dc0250142007c01d804b00c60fa41b280450d921ce432c8f8900a243ec204889d0a76152439482fb203d014639c86c9044601440748c5a80a3123c3648297054203241bc403b805206141f48659008a3ccc24780bd1c8a29cc14b803b203d00de00f870b07e2009201ac0290b99009605f8035003e00a401b8025009b1c2c00f4037848a2d92012c0a1003e00940268a010bae047c0b1803700a20d9402a805d0ca2207202ec4090bae1e1c03c8c07061a11741e8889311c6196c545912a80ab0c7c16540518052175c08f831f00a2015432886710a2e196428d912719423e2202ac079180e0c3422e876700c6059a028c2d100520fa479c8a731dde34a403191a5234e337c550826304ca0bfc43591bf064e220a01bc5d7023e196c87f86d1006e13ba026c025003e01347df8ef91f8a01747dc404d806a015400f804d00960fa428e805d14e63ce4694870d05a21f644368221043e46fc67c829d068a0c9c17f8882809b007c0128ac7003e009402a803500a2030403e82d108660fa453991011c52013487c84830f0e16a407284990a6e47744648c4b034e08241a283270ef611d4120823f0a8d014602880810096017620482d1016e147456f805d0efa225c449853d10da238c8df830319f102067978eef00c60dda028cf2905a2014425190fa80ab0094050801f00aa00d2028c02900a23dfa02ac6730c960cbc03c80bb01bd00d60b1801e804b028403c801f07d2009418f80b903160394141803511ae04e41a48bdf1f8a3f043bc8fc8806b0284012801f07d201e418f818b006a02e402a8f310196) (ReplayFast.packedGroup 6 0xac00787cf109e009c004849721f2004400690fa8023002c004800300220324007884910d643d4005800904da3ca488080c905124a5c9768005070e0ba4163803907f2077c2eb80a4802302e437690f48007002c0078027001200a4016826d0192002c0158003235e196c0088f2d0406444a008c7cf109e119c97f80110126449a008c6d1002100b6005800900520324015800f004e09b4143865b05961c2c3e7884f000646bc233804125fe028c2d48f33226241ac0608409017900a6005800f004e002413680290da2002c05480c90056000c8d786591e66080c89340298192002c015865b000646bc004802904da02a479b8203225500a600580c90056000c8d780090d9a09b432d913515d63cda008c7671e6d003e013800b00ca004401480450792002432c805320d6175c976800f011500a601380670e16002a008c06100160024016802900220272016c0610022012a014c00b0012010c0bb402781ee002a007c71d0321002e029800b1f02003c00bc0190511003e00780568017005c005805300c2019c03f91028017014c01390f3001e426400b86d3019200a428d852708c64c1c02d808708de418c2d491030396024c005802304c227bc795402980a6003c84c80c900520b243fa8f2b0046000c14386ed235e441c93491028053003c02990990192066c1368f2a804f003c02990990172005e03e800f0192014c84c802922060fb40168fbb004e00d404d910b05a6134c88686d1005e005c036403580a6440c8798467006a4422013c053005a3eec013807d0052440c1f6910f001e42640648005002a007412287d71e5643cc43588b3007500b6013807d00a600a488183ed221e003c84c80c9005a3cac3e987d710d622cc01b8005003a43cc01dc0a310ba4bb483185a905d20254163403780a6003c2d9402d804e014c0149103221e003c84c83c7002a02fc83185c1008200b2013c0530052440c887800f213203241e3802700463eec7958015017e418c1ae85c1030200b600b90f28053003c0299099019200b401380231f7600a4795402d8866003c029909900fa032401b90f30076018c0598fbb0bae09b4795816f005a443402680c101161e8c2d7851b0a76017423781df07aa35dc0a5403b80a600dc879800f213203243e9886b007601e42eb826d1e5600f48868095243100f62eb843300a6013406085af0a362df201dc053006e1f4c43590f30192418c1ae9219221a1b44054910716f2146c02d85a907d500de029800f213201f404d8043221602cc1ae8bfc80530054042400f8192014c0149103001e0fb401b90f30136442c168803b047a469c42b802305d2274c795403b80a600dc879809b2216003c168802922060fb4064823905d2337c011818c806f00a4007805322063e042338217007e00ec16780371689003e02980292206085c01f803b0192003c03590f31e560b3c01b8cfb1016212c0e7823d112608e493482e9220e0a1c01e403780a6146c29380fe805300ec10b803f0f461b44064805308661bb48878029006e003c87982cf0fba242401e82e909e61ce403d910b151616ba01ec2cf00a643cc79582f1012e08f4293803d221500a60298217007e1b4406483c700e6008c79589d305d2326c014876080e7014c7c0803b0dda443c10b803f0f461b4403982e904720234279823d0f661cb42ab81e9220e2a3442687d3016601dc39c90f302a6442a039c053042e01cc885848f0ec2326a039c21700a60b446478cdf0ec201cc05940c9a03e196402990168187153c18d8012815f0bcc17b80ae811b02342b085008133032c0238af502aa26e2008c3c1003a0042003c007013102fe0039270812b001c04a40bb800e0c2a01ec007007901de0038076816b001c552405d800e0172055c00701e9029600384608127001c1d64031800e00c2046c0070dfd022e00384ee810f001c0ab402f800e00ba042c007037101fe003821280d7001c035405b800e145a008c0070021011e12580b4806f001c1d7401b874602fa009c0850025003e00388248017024c21e4007800e01fc005808b00a61842005c07f023e014c10b8009006e002c02d800f2206443c00d82cf019e441c0238b8b2215011e10b80cf0012014c01f8013017618ac023806d8af63caa007c053001d016e029805b001f1bb4887400b806e01fc10b80130012047c0298007001602cc02d843301e643cc10b8009023e014c3a2835d001e00fc3688655002602ec09985af059e08343ee823d121208e42c482cd15160ba42828f2b2216068404b405b815601b4881400b842e002403f811f00a61d141ae8037002602ec005805b086602ac2e0801b0302050c24a82cf09d202940118f2b15463e0202dc037001e01fc10b803f0da21954004805308da085c004811f00a61d141ae803f002602ec09982cf09d2083452c8023047a1d8411c8f2b05ea030a01bc0d100fd006e05680d301aa085c00d80090cee026c167811f00a6085c05d800f002600fc06486d106ba02340558655058a21ac432880d1056211c01b8f810912021c0fe851b0bd633ec7a84037a3c216bc2e0910e8037033406b8053042e0b3c009803701b2003c01f86d10caa19d410b803f0da20b3c02980bb000e440c036805b07260c5c795814100364ba40cd40d9859e085c3b08f810442213488391030fe2))) (q (ReplayFast.packedGroup 5 0x2c5828009003a4bb4174910b1e56405c2a190f28013000c044400780060004136824f25da08dc1448387000a0064009800701320bf437a800f002e107c981801b0806058407780510011006e05d83fb098203ac018401780060004127823707fe49fc42240098006003c00092ed0026093c11b800701320a2400c82e9075209b4084810706a208ac42282c9080a0b0c66f886b00121124010864c80132254557800907a1003e001800125da004c1278237070e001c04c82fd05120064174826d00b24c0c9848845080a005c083800f04560b241618cdf10d6225400d8aaf07a2166c0108f2e8037000c000824f00260ea432340179be205841be400f8006001c000828900324bb4174824f046e0ea4083805f04560b24161886b112a2abc1e880910b35001e001800f002600041448019000e005c0d680690102007a00bc00300020a2400c92ed04da093c02880a100aa092406286f5015e020c03881d1048e0fec4dc4007800e000c009800125da093c11b838705d20ea41368033052a223436182730dea2114333822b080a20dc16486a50586337c22e886b004222541e88448800f000c0008249001e004c976824f05d20ea400b8007015e08ac0e882c9072e0b0c4dc886b080a2254001849907a6191a00bd0230cae407a007c003002600041448019000a4bb41278237070e0ba41d4826d053e04cc97c888d075602640658af5008e2fbc14a81ad1372086c34b85b7080a003c02a80170892006c15d860f00e9006e00186d50e02146c1e9889710da0b1c31c88ee802f005c323400f835e00941cf800e802f008c04780092351004e001800125da0ba412783a904da002c009801721ee3cbc2a19120802f000c009800b0e060004144801925da0ba412783a904da126400b8f3521fa3e2c0118097196e02dc40d87d70332331c1b380a6802f0b4c43881fa8027000c0058001049e0ea422892ed05d2004c80a8d652041004e001901a8017000c000824f053e2c1431b823915c22c5427582f505f20db416d84d706a2002a006c0030cb2447c00880030cb619640068001049e43ec8988adb160a407a008c003018d0036001800104da0d92004c0b10007000c004400b844e2a1a004c06f00a60032001c0090006002c3a5400380060a3a006c00b0019003e19b80b48017002c009400d8006438a005c3c7009202fc06140098012000c144826d05820112001c00b0012005c007800300160024064802b049e22b416481a919bd000e0068287001600240078003019200ac424886b0cb643fc1c281a9049e0b1c66f83210b8e0b24115822f04f2078c002801b0169003600180c90016) (q (ReplayFast.packedGroup 3 0x13c14480030016147c0068007001e00640008005016e3df2002c00d000e003c127929725da0e1c002801100024392008c0a9035a0a5408486c304e61ba41154005801e0034003800b0032005c202929725da000400280030a3e0f4c4488893109e475c5cb84f70b5214ec201849524fe011c00885891be203ac0558013016e4392009c0031f061b7c7b94011801e0034003800b0032000c28f8017080a0f4c44991d709ee14ec201849500023edc7be800f252e0a2c00a800103a63c9a007c009009d000e001800121cd002e000801121c1002600180ac800f438c000c001000e027a000c003000e0004136824f001a) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39178 : (runProg 6 (evenMask 217) (s39178,get4 s39178 0) p39178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h114 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s39178 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3397,(R (R Z7308 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z774,Z4854,Z774,Z774⟩,⟨(R (R Z1815 u67 67) u115 115),Z5498,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),Z6362,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z251,Z3615,Z7446,Z251⟩,⟨(R Z1143 u85 85),Z5002,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1957,Z5705,Z1957,Z1957⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6556 u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z374,Z3832,(R (R Z7651 u21 21) u85 85),Z374⟩,⟨(R u32 Z1419 32),Z5137,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2113,Z5870,Z2113,Z2113⟩,⟨(R Z2998 u114 114),Z6745,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z616,Z4524,Z7795,Z616⟩,⟨(R u96 Z1600 96),Z5263,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2243 48),Z6106,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,(R (R Z6973 u21 21) u85 85),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R (R Z7340 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4898,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1852 116),Z5558,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2435 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z284,Z3651,(R (R (R Z7508 u21 21) u85 85) u119 119),Z284⟩,⟨(R u32 Z1216 32),Z5054,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,Z5745,Z1993,Z1993⟩,⟨(R Z2783 u114 114),Z6592,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3871,(R (R Z7670 u21 21) u85 85),(R (R Z455 u74 74) u89 89)⟩,⟨Z1466,Z5161,Z1466,Z1466⟩,⟨(R u10 Z2146 10),Z5970,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3041,Z6803,Z3041,Z3041⟩⟩,⟨⟨Z645,Z4733,Z645,Z645⟩,⟨(R u96 Z1643 96),Z5298,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2281 112),(R Z6156 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,Z7065,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3464,Z7378,(R Z165 u2 2)⟩,⟨Z1003,Z4924,Z1003,Z1003⟩,⟨Z1899,Z5597,Z1899,Z1899⟩,⟨(R u112 Z2475 112),(R (R (R Z6477 u21 21) u85 85) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z302,Z3697,(R Z7535 u119 119),Z302⟩,⟨(R (R Z1275 u9 9) u17 17),Z5070,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2027 u119 119),Z5809,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u116 Z2878 116),Z6636,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z529,Z3976,(R (R Z7693 u89 89) u119 119),Z529⟩,⟨Z1519,Z5192,Z1519,Z1519⟩,⟨Z2193,Z6018,Z2193,Z2193⟩,⟨(R u116 Z3093 116),(R Z6836 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z667,Z4757,Z667,Z667⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2315,Z6276,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7113 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z194,Z3540,(R (R Z7424 u21 21) u85 85),Z194⟩,⟨Z1095,Z4968,Z1095,Z1095⟩,⟨Z1927,Z5649,Z1927,Z1927⟩,⟨(R u116 Z2673 116),(R Z6502 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z335,Z3759,(R (R (R Z7633 u21 21) u85 85) u89 89),Z335⟩,⟨(R (R Z1356 u74 74) u89 89),Z5105,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2064 112),Z5837,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6698 u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z4192,(R (R Z7729 u89 89) u119 119),Z557⟩,⟨(R u96 Z1558 96),Z5240,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2227,Z6062,Z2227,Z2227⟩,⟨Z3140,(R Z6878 u119 119),Z3140,Z3140⟩⟩,⟨⟨Z735,Z4782,Z735,Z735⟩,⟨Z1760,Z5442,Z1760,Z1760⟩,⟨(R Z2344 u110 110),Z6315,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3337,(R Z7148 u119 119),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z7313,(R u65 Z23 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4863,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,Z5503,Z1822,Z1822⟩,⟨(R u48 Z2408 48),Z6372,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z262,Z3619,Z7469,Z262⟩,⟨Z1147,Z5012,Z1147,Z1147⟩,⟨Z1969,Z5720,Z1969,Z1969⟩,⟨Z2762,Z6566,Z2762,Z2762⟩⟩,⟨⟨Z379,Z3849,(R (R (R Z7656 u21 21) u85 85) u119 119),Z379⟩,⟨(R u32 Z1430 32),Z5141,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2121,Z5879,Z2121,Z2121⟩,⟨Z3006,Z6769,Z3006,Z3006⟩⟩,⟨⟨Z621,Z4564,Z7802,Z621⟩,⟨(R u96 Z1604 96),Z5267,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2253 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3182,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3446,(R Z7345 u89 89),(R u1 Z101 1)⟩,⟨Z926,Z4903,Z926,Z926⟩,⟨(R u116 Z1858 116),Z5565,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2457 48),(R (R Z6455 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z289,Z3660,(R Z7512 u89 89),Z289⟩,⟨Z1224,Z5058,Z1224,Z1224⟩,⟨Z1999,Z5785,Z1999,Z1999⟩,⟨(R u51 Z2794 51),Z6599,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u10 Z478 10),Z3875,(R (R Z7679 u21 21) u85 85),(R u10 Z478 10)⟩,⟨Z1482,Z5171,Z1482,Z1482⟩,⟨Z2164,(R (R Z5983 u21 21) u85 85),Z2164,Z2164⟩,⟨(R Z3049 u115 115),(R (R Z6819 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z650,Z4738,Z650,Z650⟩,⟨(R u96 Z1647 96),Z5306,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2295,Z6234,Z2295,Z2295⟩,⟨Z3236,(R (R Z7083 u21 21) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z181,Z3491,Z7391,Z181⟩,⟨(R u83 Z1016 83),Z4929,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1906,Z5610,Z1906,Z1906⟩,⟨(R u112 Z2483 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z308,Z3704,Z7539,Z308⟩,⟨Z1307,Z5078,Z1307,Z1307⟩,⟨(R u48 Z2032 48),Z5813,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),Z6644,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z533 u9 9),Z4028,(R Z7703 u89 89),(R Z533 u9 9)⟩,⟨(R u32 Z1523 32),Z5211,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2204,Z6028,Z2204,Z2204⟩,⟨Z3109,(R Z6844 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z671,Z4762,Z671,Z671⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨Z2332,Z6286,Z2332,Z2332⟩,⟨Z3317,(R (R Z7117 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3559,(R (R Z7429 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1114,Z4981,Z1114,Z1114⟩,⟨Z1932,Z5673,Z1932,Z1932⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6520 u89 89) u119 119),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z342,Z3763,(R (R (R Z7638 u21 21) u85 85) u89 89),Z342⟩,⟨Z1360,Z5114,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z5855,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2976,Z6708,Z2976,Z2976⟩⟩,⟨⟨(R Z563 u67 67),Z4236,Z7745,(R Z563 u67 67)⟩,⟨Z1572,Z5248,Z1572,Z1572⟩,⟨Z2231,Z6067,Z2231,Z2231⟩,⟨Z3151,(R (R Z6889 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z739,Z4805,Z739,Z739⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u48 Z2350 48),Z6322,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,Z7155,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3422,Z7319,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4868,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1840,Z5508,Z1840,Z1840⟩,⟨Z2427,(R Z6388 u119 119),Z2427,Z2427⟩⟩,⟨⟨(R Z270 u2 2),Z3635,Z7487,(R Z270 u2 2)⟩,⟨(R u83 Z1180 83),Z5025,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R Z1975 u110 110),Z5727,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2769,Z6571,Z2769,Z2769⟩⟩,⟨⟨Z400,Z3860,(R (R Z7660 u21 21) u85 85),Z400⟩,⟨(R u96 Z1444 96),Z5145,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2130,Z5946,Z2130,Z2130⟩,⟨(R u51 Z3019 51),Z6778,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z632,Z4616,(R Z7843 u119 119),Z632⟩,⟨(R u96 Z1608 96),Z5280,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2260 48),Z6130,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3193,(R (R Z6988 u89 89) u119 119),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z147,Z3452,Z7354,Z147⟩,⟨(R (R Z934 u81 81) u114 114),Z4909,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1866,Z5580,Z1866,Z1866⟩,⟨(R u48 Z2462 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z293,Z3668,(R (R Z7518 u89 89) u119 119),Z293⟩,⟨(R u96 Z1236 96),Z5062,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z5795,Z2010,Z2010⟩,⟨(R u51 Z2804 51),Z6612,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3879,(R (R (R Z7683 u21 21) u85 85) u119 119),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1502,Z5178,Z1502,Z1502⟩,⟨(R Z2183 u110 110),Z5992,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3073 u52 52),(R (R Z6824 u21 21) u85 85),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z656,Z4743,Z656,Z656⟩,⟨(R u96 Z1651 96),Z5312,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2306,(R (R Z6246 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3260,(R Z7091 u119 119),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z185,Z3510,Z7402,Z185⟩,⟨(R u83 Z1021 83),Z4935,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1917,Z5624,Z1917,Z1917⟩,⟨(R u113 Z2515 113),(R (R Z6488 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z3722,Z7545,Z320⟩,⟨Z1316,Z5093,Z1316,Z1316⟩,⟨(R u48 Z2041 48),Z5825,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),(R Z6676 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z539,Z4100,(R Z7710 u89 89),Z539⟩,⟨(R u32 Z1534 32),Z5227,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2211,Z6040,Z2211,Z2211⟩,⟨(R Z3128 u57 57),Z6853,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z679,Z4772,Z679,Z679⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5434,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2336,Z6294,Z2336,Z2336⟩,⟨Z3323,(R Z7126 u89 89),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3575,(R (R Z7433 u21 21) u85 85),(R u65 Z225 65)⟩,⟨Z1133,Z4986,Z1133,Z1133⟩,⟨Z1946,Z5684,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R Z6532 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3817,(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z349 u67 67)⟩,⟨(R Z1385 u19 19),Z5120,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨Z2984,(R Z6720 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R u10 Z568 10),Z4320,Z7753,(R u10 Z568 10)⟩,⟨(R u32 Z1576 32),Z5253,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨Z3155,(R (R Z6920 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z749,Z4817,Z749,Z749⟩,⟨(R u51 Z1775 51),Z5475,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2360 48),Z6340,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,(R Z7168 u119 119),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3428,(R (R Z7335 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z894,Z4882,Z894,Z894⟩,⟨Z1846,Z5520,Z1846,Z1846⟩,⟨(R u112 Z2431 112),Z6396,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z277,Z3642,(R (R Z7503 u21 21) u85 85),Z277⟩,⟨(R u32 Z1209 32),Z5042,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1988,Z5733,Z1988,Z1988⟩,⟨Z2776,Z6584,Z2776,Z2776⟩⟩,⟨⟨Z405,Z3864,(R (R Z7665 u21 21) u85 85),Z405⟩,⟨(R u96 Z1452 96),Z5157,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2135,Z5955,Z2135,Z2135⟩,⟨Z3031,(R Z6795 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R Z639 u9 9),Z4688,(R Z7851 u119 119),(R Z639 u9 9)⟩,⟨(R u32 Z1633 32),Z5287,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2274 112),Z6142,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u110 110),Z7054,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨Z160,Z3458,Z7369,Z160⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4916,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5584,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2468 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z297,Z3677,Z7528,Z297⟩,⟨(R u96 Z1244 96),Z5066,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2021,Z5800,Z2021,Z2021⟩,⟨(R Z2861 u52 52),Z6620,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z519,Z3883,(R (R Z7687 u21 21) u85 85),Z519⟩,⟨(R Z1515 u89 89),Z5185,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6004,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u116 Z3080 116),(R (R Z6828 u21 21) u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z660,Z4750,Z660,Z660⟩,⟨(R u96 Z1655 96),Z5368,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2311,Z6254,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7108 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3528,(R Z7407 u119 119),(R Z189 u67 67)⟩,⟨(R u116 (R u83 Z1025 83) 116),Z4956,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z1922,Z5637,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z6492 u21 21) u85 85),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z326,Z3741,Z7550,Z326⟩,⟨Z1348,Z5098,Z1348,Z1348⟩,⟨(R u48 Z2048 48),Z5832,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z6688,Z2958,Z2958⟩⟩,⟨⟨Z545,Z4152,(R Z7716 u89 89),Z545⟩,⟨(R u96 Z1548 96),Z5233,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2223,Z6048,Z2223,Z2223⟩,⟨Z3133,Z6861,Z3133,Z3133⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4778,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1751,Z5438,Z1751,Z1751⟩,⟨Z2340,(R Z6308 u89 89),Z2340,Z2340⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3595,(R (R Z7440 u89 89) u119 119),(R u65 Z238 65)⟩,⟨Z1139,Z4994,Z1139,Z1139⟩,⟨Z1951,Z5697,Z1951,Z1951⟩,⟨Z2748,Z6540,Z2748,Z2748⟩⟩,⟨⟨Z354,Z3828,(R (R Z7647 u21 21) u85 85),Z354⟩,⟨(R u83 Z1404 83),Z5127,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5865,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R (R Z6736 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z600,Z4508,Z7774,Z600⟩,⟨(R u32 Z1580 32),Z5259,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2239,Z6094,Z2239,Z2239⟩,⟨Z3163,(R Z6955 u119 119),Z3163,Z3163⟩⟩,⟨⟨Z765,Z4831,Z765,Z765⟩,⟨(R Z1787 u33 33),Z5480,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2364 48),Z6348,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R (R Z7295 u21 21) u85 85),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3399,(R Z7309 u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z775,Z4858,Z775,Z775⟩,⟨(R (R Z1817 u67 67) u115 115),Z5499,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z6364,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z255,Z3616,Z7452,Z255⟩,⟨(R Z1144 u85 85),Z5005,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1960,Z5706,Z1960,Z1960⟩,⟨(R (R Z2756 u50 50) u53 53),Z6558,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z375,Z3842,(R (R Z7652 u21 21) u85 85),Z375⟩,⟨(R u32 Z1420 32),Z5138,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2115,Z5871,Z2115,Z2115⟩,⟨Z2999,Z6765,Z2999,Z2999⟩⟩,⟨⟨(R Z617 u74 74),Z4532,(R Z7799 u119 119),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),Z5264,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2247 48),Z6110,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3179,(R (R Z6974 u21 21) u85 85),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,(R (R Z7341 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z920,Z4900,Z920,Z920⟩,⟨Z1853,Z5562,Z1853,Z1853⟩,⟨(R u112 Z2436 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z286,Z3654,(R (R Z7509 u21 21) u85 85),Z286⟩,⟨(R u32 Z1218 32),Z5055,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,Z5746,Z1996,Z1996⟩,⟨(R Z2785 u114 114),Z6594,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u10 Z471 10),Z3872,(R (R Z7671 u21 21) u85 85),(R u10 Z471 10)⟩,⟨Z1472,Z5163,Z1472,Z1472⟩,⟨(R u10 Z2151 10),Z5974,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3044,Z6804,Z3044,Z3044⟩⟩,⟨⟨Z646,Z4734,Z646,Z646⟩,⟨(R u96 Z1644 96),Z5303,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2285 112),Z6158,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3228,Z7066,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z178,Z3465,(R Z7379 u119 119),Z178⟩,⟨(R (R Z1013 u19 19) u52 52),Z4926,(R (R Z1013 u19 19) u52 52),(R (R Z1013 u19 19) u52 52)⟩,⟨Z1900,Z5601,Z1900,Z1900⟩,⟨(R u112 Z2476 112),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z304,Z3699,Z7536,Z304⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5071,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2028 u119 119),Z5810,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u116 Z2879 116),(R Z6638 u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z530,Z3980,(R Z7700 u89 89),Z530⟩,⟨(R u32 Z1520 32),Z5197,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2199,Z6020,Z2199,Z2199⟩,⟨Z3101,(R Z6837 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z668,Z4758,Z668,Z668⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5423,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2318,(R Z6278 u119 119),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3546,(R (R Z7425 u21 21) u85 85),(R u1 Z195 1)⟩,⟨Z1107,Z4971,Z1107,Z1107⟩,⟨Z1929,Z5652,Z1929,Z1929⟩,⟨(R u116 Z2674 116),(R Z6504 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z336,Z3760,(R (R (R Z7634 u21 21) u85 85) u89 89),Z336⟩,⟨(R (R Z1357 u74 74) u89 89),Z5106,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2065 112),Z5849,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6700 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4212,Z7733,(R Z559 u67 67)⟩,⟨(R u96 Z1559 96),Z5241,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2228,Z6063,Z2228,Z2228⟩,⟨Z3141,Z6881,Z3141,Z3141⟩⟩,⟨⟨Z736,Z4783,Z736,Z736⟩,⟨(R Z1761 u114 114),Z5453,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2345 u110 110),Z6318,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3339,Z7150,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,Z7315,(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4865,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1825,Z5505,Z1825,Z1825⟩,⟨(R u48 Z2409 48),Z6374,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z263,Z3620,(R Z7470 u119 119),Z263⟩,⟨Z1148,Z5014,Z1148,Z1148⟩,⟨(R Z1971 u110 110),Z5721,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2763,Z6568,Z2763,Z2763⟩⟩,⟨⟨Z380,Z3854,(R (R Z7657 u21 21) u85 85),Z380⟩,⟨(R u32 Z1431 32),Z5142,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2122,(R (R Z5907 u21 21) u85 85),Z2122,Z2122⟩,⟨(R u51 Z3007 51),(R Z6775 u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z622,Z4568,(R Z7812 u119 119),Z622⟩,⟨(R u96 Z1605 96),Z5272,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2254 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,(R (R Z6979 u21 21) u85 85),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3447,(R (R Z7349 u89 89) u119 119),(R u1 Z103 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z4904,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u116 Z1860 116),Z5569,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2458 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z290,Z3661,(R Z7513 u89 89),Z290⟩,⟨(R u96 Z1229 96),Z5059,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,Z5788,Z2002,Z2002⟩,⟨Z2795,Z6600,Z2795,Z2795⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3876,(R (R Z7680 u21 21) u85 85),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1485,Z5173,Z1485,Z1485⟩,⟨Z2165,(R Z5986 u89 89),Z2165,Z2165⟩,⟨(R Z3050 u115 115),(R (R Z6820 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z651,Z4740,Z651,Z651⟩,⟨(R u96 Z1648 96),Z5307,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2300,Z6236,Z2300,Z2300⟩,⟨Z3249,(R Z7084 u89 89),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z182,Z3493,Z7396,Z182⟩,⟨(R u83 Z1017 83),Z4930,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1907,Z5618,Z1907,Z1907⟩,⟨(R u112 Z2484 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z309,Z3706,(R Z7542 u119 119),Z309⟩,⟨(R u10 Z1310 10),Z5083,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u48 Z2035 48),Z5814,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),Z6646,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z534 u9 9),Z4072,(R Z7704 u89 89),(R Z534 u9 9)⟩,⟨(R u32 Z1531 32),Z5213,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2205,Z6030,Z2205,Z2205⟩,⟨Z3115,Z6846,Z3115,Z3115⟩⟩,⟨⟨(R u10 Z676 10),Z4763,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1723,Z5431,Z1723,Z1723⟩,⟨Z2333,Z6288,Z2333,Z2333⟩,⟨Z3318,(R Z7120 u89 89),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3560,(R (R (R Z7430 u21 21) u85 85) u119 119),(R u1 Z207 1)⟩,⟨Z1115,Z4982,Z1115,Z1115⟩,⟨Z1934,Z5674,Z1934,Z1934⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6524 u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z346,Z3764,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z346⟩,⟨Z1363,Z5116,Z1363,Z1363⟩,⟨(R u112 Z2073 112),Z5857,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,Z6710,Z2978,Z2978⟩⟩,⟨⟨(R Z564 u67 67),Z4260,Z7746,(R Z564 u67 67)⟩,⟨(R u32 Z1573 32),Z5249,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2232,Z6070,Z2232,Z2232⟩,⟨Z3152,Z6893,Z3152,Z3152⟩⟩,⟨⟨Z740,Z4807,Z740,Z740⟩,⟨Z1770,Z5463,Z1770,Z1770⟩,⟨(R u48 Z2351 48),Z6324,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3359,(R Z7163 u119 119),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3424,(R (R (R Z7332 u21 21) u85 85) u89 89),(R u65 Z62 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4870,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1843 u52 52),Z5511,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2428 112),Z6390,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3637,Z7488,(R Z272 u2 2)⟩,⟨(R u83 Z1191 83),Z5027,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z1976 u110 110),Z5728,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2770,Z6572,Z2770,Z2770⟩⟩,⟨⟨Z401,Z3861,(R (R Z7662 u21 21) u85 85),Z401⟩,⟨(R u96 Z1445 96),Z5146,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2131,Z5950,Z2131,Z2131⟩,⟨Z3026,(R (R Z6781 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨Z633,Z4628,(R Z7845 u119 119),Z633⟩,⟨(R u32 Z1628 32),Z5281,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2261 48),Z6132,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3202,(R Z7012 u119 119),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z149,Z3454,(R Z7358 u119 119),Z149⟩,⟨(R u83 Z967 83),Z4910,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1871,Z5581,Z1871,Z1871⟩,⟨(R u48 Z2463 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z294,Z3670,(R Z7521 u89 89),Z294⟩,⟨(R u96 Z1238 96),Z5063,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z5796,Z2014,Z2014⟩,⟨(R u51 Z2805 51),(R Z6614 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z512,Z3880,(R (R (R Z7684 u21 21) u85 85) u119 119),Z512⟩,⟨Z1508,Z5182,Z1508,Z1508⟩,⟨(R (R Z2184 u74 74) u110 110),Z5994,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3075,(R (R (R Z6825 u21 21) u85 85) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z657,Z4744,Z657,Z657⟩,⟨(R u96 Z1652 96),Z5314,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2307,(R (R Z6248 u21 21) u85 85),Z2307,Z2307⟩,⟨(R Z3261 u119 119),Z7093,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z186,Z3512,Z7403,Z186⟩,⟨(R u116 (R u83 Z1022 83) 116),Z4936,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1918,Z5625,Z1918,Z1918⟩,⟨(R u113 Z2516 113),(R (R Z6489 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z322,Z3733,Z7547,Z322⟩,⟨(R u10 Z1317 10),Z5094,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u48 Z2044 48),Z5827,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z6680,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z541,Z4116,(R Z7711 u89 89),Z541⟩,⟨(R u32 Z1535 32),Z5230,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2214,Z6042,Z2214,Z2214⟩,⟨(R (R Z3130 u53 53) u57 57),Z6855,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z680,Z4773,Z680,Z680⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5435,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2337,Z6296,Z2337,Z2337⟩,⟨Z3325,Z7129,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3577,(R Z7435 u89 89),(R u65 Z227 65)⟩,⟨Z1134,Z4989,Z1134,Z1134⟩,⟨Z1948,Z5686,Z1948,Z1948⟩,⟨(R u113 Z2724 113),Z6534,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3823,(R (R Z7643 u21 21) u85 85),(R Z351 u67 67)⟩,⟨(R u83 Z1394 83),Z5122,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2084,Z5862,Z2084,Z2084⟩,⟨Z2985,(R Z6727 u119 119),Z2985,Z2985⟩⟩,⟨⟨(R u10 Z569 10),Z4400,(R Z7765 u119 119),(R u10 Z569 10)⟩,⟨(R u32 Z1577 32),Z5256,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2236,(R Z6088 u119 119),Z2236,Z2236⟩,⟨Z3156,(R (R Z6934 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z761,Z4823,Z761,Z761⟩,⟨(R u51 Z1782 51),Z5476,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2361 48),Z6342,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3380,(R Z7169 u119 119),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3430,(R (R Z7336 u21 21) u85 85),(R u65 Z68 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4895,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u116 Z1847 116),Z5538,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2432 112),Z6398,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z281,Z3644,(R (R Z7504 u21 21) u85 85),Z281⟩,⟨(R u32 Z1210 32),Z5046,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z5742,Z1989,Z1989⟩,⟨Z2780,(R Z6586 u119 119),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R (R Z7666 u21 21) u85 85),(R u65 Z443 65)⟩,⟨(R u96 Z1456 96),Z5158,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨Z3032,Z6797,Z3032,Z3032⟩⟩,⟨⟨(R Z640 u9 9),Z4692,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1636 32),Z5288,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2275 112),Z6150,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3208 u110 110),(R (R Z7056 u21 21) u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨Z161,Z3460,Z7370,Z161⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4919,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5585,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u48 Z2471 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z298,Z3679,Z7529,Z298⟩,⟨(R u96 Z1245 96),Z5067,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2024 u119 119),Z5803,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2864,Z6624,Z2864,Z2864⟩⟩,⟨⟨Z520,Z3884,(R Z7688 u89 89),Z520⟩,⟨(R Z1516 u85 85),Z5186,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2189,Z6012,Z2189,Z2189⟩,⟨Z3081,(R Z6830 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z663,Z4751,Z663,Z663⟩,⟨(R u96 Z1656 96),Z5414,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2312,Z6258,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7109 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3531,Z7409,(R Z190 u67 67)⟩,⟨(R u116 Z1028 116),Z4957,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1923,Z5644,Z1923,Z1923⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6494 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z329,Z3752,Z7551,Z329⟩,⟨Z1351,Z5100,Z1351,Z1351⟩,⟨(R u48 Z2050 48),Z5833,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z6692 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z548,Z4168,(R Z7717 u89 89),Z548⟩,⟨(R u96 Z1549 96),Z5235,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2224,(R (R Z6054 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3134,Z6864,Z3134,Z3134⟩⟩,⟨⟨(R Z721 u110 110),Z4779,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1753,Z5439,Z1753,Z1753⟩,⟨Z2341,Z6310,Z2341,Z2341⟩,⟨Z3331,Z7136,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3596,(R Z7442 u89 89),(R Z244 u85 85)⟩,⟨Z1140,Z4996,Z1140,Z1140⟩,⟨Z1953,Z5700,Z1953,Z1953⟩,⟨Z2749,Z6542,Z2749,Z2749⟩⟩,⟨⟨Z356,Z3829,(R (R (R Z7648 u21 21) u85 85) u119 119),Z356⟩,⟨(R u83 Z1406 83),Z5128,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5867,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R Z6737 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z612 u74 74),Z4512,Z7790,(R Z612 u74 74)⟩,⟨(R u32 Z1581 32),Z5260,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2240,Z6096,Z2240,Z2240⟩,⟨Z3164,Z6957,Z3164,Z3164⟩⟩,⟨⟨Z771,Z4841,Z771,Z771⟩,⟨Z1796,Z5484,Z1796,Z1796⟩,⟨Z2401,(R (R Z6353 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3393,Z7302,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7310,(R u65 Z20 65)⟩,⟨Z777,Z4861,Z777,Z777⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u48 Z2406 48),Z6366,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z256,Z3617,Z7460,Z256⟩,⟨(R Z1145 u85 85),Z5007,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1963,Z5707,Z1963,Z1963⟩,⟨(R (R Z2757 u50 50) u53 53),Z6560,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z377,Z3847,(R (R Z7653 u21 21) u85 85),Z377⟩,⟨(R u32 Z1425 32),Z5139,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2116,Z5872,Z2116,Z2116⟩,⟨(R u51 Z3004 51),(R (R Z6767 u21 21) u85 85),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z618,Z4536,Z7800,Z618⟩,⟨(R u96 Z1602 96),Z5265,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2248 48),Z6112,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3180,(R (R Z6975 u21 21) u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3443,(R (R Z7342 u21 21) u85 85),(R u1 Z92 1)⟩,⟨Z921,Z4901,Z921,Z921⟩,⟨(R u116 Z1854 116),Z5563,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2437 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z287,Z3656,(R (R Z7510 u21 21) u85 85),Z287⟩,⟨(R u32 Z1219 32),Z5056,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1997,Z5749,Z1997,Z1997⟩,⟨(R Z2786 u114 114),Z6596,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u10 Z472 10),Z3873,(R (R Z7672 u21 21) u85 85),(R u10 Z472 10)⟩,⟨Z1476,Z5164,Z1476,Z1476⟩,⟨(R u10 Z2154 10),(R (R Z5981 u21 21) u85 85),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R Z3046 u115 115),Z6805,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z647,Z4736,Z647,Z647⟩,⟨(R u96 Z1645 96),Z5304,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2286 112),Z6162,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,(R (R Z7070 u21 21) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z179,Z3467,(R Z7388 u119 119),Z179⟩,⟨(R (R Z1014 u19 19) u52 52),Z4927,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1901,Z5602,Z1901,Z1901⟩,⟨(R u112 Z2481 112),(R (R (R Z6479 u21 21) u85 85) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z305,Z3701,Z7537,Z305⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5072,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2029 u119 119),Z5811,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u116 Z2885 116),(R Z6640 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z531,Z3988,(R (R Z7701 u89 89) u119 119),Z531⟩,⟨(R u32 Z1521 32),Z5203,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2202,Z6022,Z2202,Z2202⟩,⟨Z3105,(R Z6838 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z669,Z4760,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5427,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2319,Z6282,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7115 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3553,(R (R Z7426 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1112,Z4979,Z1112,Z1112⟩,⟨Z1930,Z5658,Z1930,Z1930⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6506 u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z340,Z3761,(R (R (R Z7635 u21 21) u85 85) u89 89),Z340⟩,⟨(R (R Z1358 u74 74) u89 89),Z5107,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2067 112),Z5851,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6702,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4224,Z7741,(R Z560 u67 67)⟩,⟨(R u96 Z1560 96),Z5242,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2229,Z6064,Z2229,Z2229⟩,⟨Z3145,Z6882,Z3145,Z3145⟩⟩,⟨⟨Z737,Z4799,Z737,Z737⟩,⟨(R Z1762 u114 114),Z5455,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2346 u110 110),Z6319,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3341,Z7151,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3418,(R Z7316 u119 119),(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4866,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1827,Z5506,Z1827,Z1827⟩,⟨(R u48 Z2410 48),Z6382,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z267,Z3632,(R Z7484 u119 119),Z267⟩,⟨(R (R Z1170 u19 19) u21 21),Z5016,(R (R Z1170 u19 19) u21 21),(R (R Z1170 u19 19) u21 21)⟩,⟨(R Z1972 u110 110),Z5723,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2764,Z6569,Z2764,Z2764⟩⟩,⟨⟨Z386,Z3858,(R (R Z7658 u21 21) u85 85),Z386⟩,⟨(R u32 Z1432 32),Z5143,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2125,(R Z5938 u119 119),Z2125,Z2125⟩,⟨Z3009,Z6776,Z3009,Z3009⟩⟩,⟨⟨Z626,Z4584,Z7815,Z626⟩,⟨(R u96 Z1606 96),Z5277,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2255 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3189,(R (R Z6980 u21 21) u85 85),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z141,Z3449,(R Z7351 u89 89),Z141⟩,⟨(R (R Z932 u81 81) u114 114),Z4906,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u116 Z1863 116),Z5578,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2460 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z291,Z3665,(R Z7514 u89 89),Z291⟩,⟨(R u96 Z1232 96),Z5060,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,Z5792,Z2004,Z2004⟩,⟨Z2796,Z6602,Z2796,Z2796⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3877,(R (R Z7681 u21 21) u85 85),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1489,Z5176,Z1489,Z1489⟩,⟨Z2170,(R Z5988 u89 89),Z2170,Z2170⟩,⟨(R Z3051 u115 115),(R (R Z6821 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z652,Z4741,Z652,Z652⟩,⟨(R u96 Z1649 96),Z5309,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2302,Z6238,Z2302,Z2302⟩,⟨Z3253,Z7085,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z183,Z3495,(R (R Z7399 u21 21) u85 85),Z183⟩,⟨(R u83 Z1018 83),Z4931,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1911,Z5621,Z1911,Z1911⟩,⟨(R u112 Z2485 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z310,Z3716,Z7543,Z310⟩,⟨(R u10 Z1313 10),Z5089,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u48 Z2038 48),Z5815,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),Z6648,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z536 u9 9),Z4080,(R Z7707 u89 89),(R Z536 u9 9)⟩,⟨(R u32 Z1532 32),Z5217,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2209,Z6032,Z2209,Z2209⟩,⟨Z3121,Z6847,Z3121,Z3121⟩⟩,⟨⟨(R u10 Z677 10),Z4767,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5432,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2334,Z6290,Z2334,Z2334⟩,⟨Z3319,(R (R Z7124 u89 89) u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3561,(R (R Z7431 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R Z1119 u21 21),Z4984,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1936,Z5679,Z1936,Z1936⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6526 u89 89),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3813,(R (R (R Z7640 u21 21) u85 85) u89 89),(R Z347 u67 67)⟩,⟨Z1372,Z5117,Z1372,Z1372⟩,⟨(R u112 Z2074 112),Z5859,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2979,Z6712,Z2979,Z2979⟩⟩,⟨⟨Z565,Z4276,Z7747,Z565⟩,⟨(R u32 Z1574 32),Z5250,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2233,Z6074,Z2233,Z2233⟩,⟨Z3153,Z6894,Z3153,Z3153⟩⟩,⟨⟨Z747,Z4811,Z747,Z747⟩,⟨(R u51 Z1771 51),Z5473,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2352 48),Z6332,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7165,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3425,(R (R Z7333 u21 21) u85 85),(R u65 Z64 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4875,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1844 u52 52),Z5514,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2429 112),Z6392,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z275,Z3639,(R (R (R Z7501 u21 21) u85 85) u89 89),Z275⟩,⟨(R (R Z1198 u85 85) u119 119),Z5030,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨Z2774,Z6574,Z2774,Z2774⟩⟩,⟨⟨Z403,Z3862,(R (R (R Z7663 u21 21) u85 85) u119 119),Z403⟩,⟨(R u96 Z1446 96),Z5147,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2133,Z5951,Z2133,Z2133⟩,⟨Z3028,Z6788,Z3028,Z3028⟩⟩,⟨⟨Z634,Z4652,(R Z7849 u119 119),Z634⟩,⟨(R u32 Z1629 32),Z5283,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2269 112),Z6134,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3205 u110 110),(R Z7031 u119 119),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨Z158,Z3455,Z7361,Z158⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4911,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1873,Z5582,Z1873,Z1873⟩,⟨(R u48 Z2466 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z295,Z3672,Z7524,Z295⟩,⟨(R u96 Z1241 96),Z5064,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z5798,Z2016,Z2016⟩,⟨Z2807,(R Z6616 u119 119),Z2807,Z2807⟩⟩,⟨⟨Z517,Z3881,(R (R Z7685 u21 21) u85 85),Z517⟩,⟨(R (R Z1513 u85 85) u89 89),Z5183,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5998,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z3077 u52 52),(R (R Z6826 u21 21) u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z658,Z4745,Z658,Z658⟩,⟨(R u96 Z1653 96),Z5342,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2308,(R Z6250 u89 89),Z2308,Z2308⟩,⟨(R Z3262 u119 119),Z7094,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z3514,Z7404,Z187⟩,⟨(R u83 Z1023 83),Z4942,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1919,Z5634,Z1919,Z1919⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R Z6490 u21 21) u85 85),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z323,Z3735,(R Z7548 u119 119),Z323⟩,⟨(R u10 Z1324 10),Z5095,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u48 Z2045 48),Z5830,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2942 u89 89),Z6684,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z542,Z4124,(R (R Z7714 u89 89) u119 119),Z542⟩,⟨(R u96 Z1546 96),Z5231,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2217,Z6044,Z2217,Z2217⟩,⟨(R (R Z3131 u53 53) u57 57),Z6856,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4774,Z695,Z695⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5436,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2338,(R (R Z6302 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3326,(R Z7133 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3578,(R Z7436 u89 89),(R u65 Z231 65)⟩,⟨Z1137,Z4992,Z1137,Z1137⟩,⟨Z1949,Z5687,Z1949,Z1949⟩,⟨(R (R Z2731 u85 85) u119 119),Z6536,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R Z352 u67 67),Z3826,(R (R Z7644 u21 21) u85 85),(R Z352 u67 67)⟩,⟨(R u83 Z1395 83),Z5123,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5863,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2988,Z6729,Z2988,Z2988⟩⟩,⟨⟨(R u10 Z581 10),Z4416,(R Z7772 u119 119),(R u10 Z581 10)⟩,⟨(R u32 Z1578 32),Z5257,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2237,Z6090,Z2237,Z2237⟩,⟨Z3157,(R (R Z6947 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨Z763,Z4825,Z763,Z763⟩,⟨Z1783,Z5478,Z1783,Z1783⟩,⟨(R u48 Z2362 48),Z6344,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7170,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3432,(R (R Z7338 u21 21) u85 85),(R u65 Z71 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4896,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1848,Z5541,Z1848,Z1848⟩,⟨(R u112 Z2433 112),Z6400,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z282,Z3645,(R (R Z7505 u21 21) u85 85),Z282⟩,⟨(R u32 Z1212 32),Z5051,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1990,Z5743,Z1990,Z1990⟩,⟨(R Z2781 u114 114),(R Z6588 u119 119),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R (R Z7668 u21 21) u85 85),(R u65 Z447 65)⟩,⟨(R u96 Z1457 96),Z5159,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2144,Z5958,Z2144,Z2144⟩,⟨Z3035,Z6798,Z3035,Z3035⟩⟩,⟨⟨(R Z643 u9 9),Z4720,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1640 32),Z5291,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2279 112),Z6152,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3210 u110 110),(R Z7057 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3462,(R Z7373 u119 119),(R Z162 u2 2)⟩,⟨Z989,Z4920,Z989,Z989⟩,⟨(R (R Z1896 u33 33) u53 53),Z5586,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2473 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z299,Z3680,Z7531,Z299⟩,⟨(R u96 Z1247 96),Z5068,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,Z5805,Z2025,Z2025⟩,⟨(R Z2865 u52 52),Z6628,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z521,Z3885,(R Z7689 u89 89),Z521⟩,⟨(R (R Z1517 u85 85) u89 89),Z5189,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2191,(R Z6014 u119 119),Z2191,Z2191⟩,⟨(R u116 Z3086 116),(R Z6834 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z665,Z4754,Z665,Z665⟩,⟨(R u96 Z1657 96),Z5417,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2313,Z6268,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7110 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3533,Z7410,(R Z191 u67 67)⟩,⟨(R u116 Z1030 116),Z4959,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,⟨(R u116 Z2671 116),(R Z6496 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z330,Z3756,Z7558,Z330⟩,⟨(R (R Z1354 u74 74) u89 89),Z5101,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2058 112),Z5834,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R Z6694 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z550,Z4172,(R Z7726 u89 89),Z550⟩,⟨(R u96 Z1556 96),Z5236,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2225,(R (R Z6056 u21 21) u85 85),Z2225,Z2225⟩,⟨Z3137,Z6867,Z3137,Z3137⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4780,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1756,Z5440,Z1756,Z1756⟩,⟨(R Z2342 u110 110),Z6311,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3333,Z7142,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z247,Z3613,(R Z7443 u89 89),Z247⟩,⟨Z1141,Z5000,Z1141,Z1141⟩,⟨Z1954,Z5702,Z1954,Z1954⟩,⟨Z2750,Z6544,Z2750,Z2750⟩⟩,⟨⟨Z357,Z3830,(R (R Z7649 u21 21) u85 85),Z357⟩,⟨(R Z1409 u89 89),Z5132,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2110,Z5868,Z2110,Z2110⟩,⟨(R Z2996 u114 114),Z6738,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z4516,(R Z7791 u119 119),(R Z613 u74 74)⟩,⟨(R u32 Z1582 32),Z5261,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2241,Z6098,Z2241,Z2241⟩,⟨Z3168,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3168,Z3168⟩⟩,⟨⟨Z772,Z4843,Z772,Z772⟩,⟨(R Z1812 u115 115),Z5487,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2402 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R Z7303 u119 119),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7312,(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4862,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1819,Z5502,Z1819,Z1819⟩,⟨(R u48 Z2407 48),Z6370,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z261,Z3618,Z7465,Z261⟩,⟨(R Z1146 u85 85),Z5011,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1966,Z5712,Z1966,Z1966⟩,⟨(R (R Z2759 u50 50) u53 53),Z6564,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z3848,(R (R Z7655 u21 21) u85 85),Z378⟩,⟨(R u32 Z1426 32),Z5140,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2119,Z5875,Z2119,Z2119⟩,⟨Z3005,(R Z6768 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z620,Z4548,Z7801,Z620⟩,⟨(R u96 Z1603 96),Z5266,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2249 48),Z6114,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R (R Z6977 u21 21) u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3445,(R Z7344 u89 89),(R u1 Z99 1)⟩,⟨Z923,Z4902,Z923,Z923⟩,⟨(R u116 Z1856 116),Z5564,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2456 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z288,Z3658,(R (R Z7511 u21 21) u85 85),Z288⟩,⟨(R u32 Z1221 32),Z5057,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1998,Z5752,Z1998,Z1998⟩,⟨(R u51 Z2792 51),Z6598,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u10 Z475 10),Z3874,(R (R (R Z7678 u21 21) u85 85) u119 119),(R u10 Z475 10)⟩,⟨Z1479,Z5167,Z1479,Z1479⟩,⟨(R u10 Z2156 10),(R (R Z5982 u21 21) u85 85),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R Z3047 u115 115),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z648,Z4737,Z648,Z648⟩,⟨(R u96 Z1646 96),Z5305,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2287 112),Z6166,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3235,Z7079,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z180,Z3488,Z7390,Z180⟩,⟨(R Z1015 u52 52),Z4928,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1905,Z5603,Z1905,Z1905⟩,⟨(R u112 Z2482 112),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z307,Z3703,Z7538,Z307⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5077,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨(R Z2890 u119 119),Z6642,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z532,Z4024,(R Z7702 u89 89),Z532⟩,⟨(R u32 Z1522 32),Z5209,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2203,Z6026,Z2203,Z2203⟩,⟨Z3108,Z6840,Z3108,Z3108⟩⟩,⟨⟨Z670,Z4761,Z670,Z670⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5429,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2320,Z6284,Z2320,Z2320⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7116 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3555,(R (R Z7427 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1113,Z4980,Z1113,Z1113⟩,⟨Z1931,Z5671,Z1931,Z1931⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6516 u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z341,Z3762,(R (R (R Z7636 u21 21) u85 85) u89 89),Z341⟩,⟨(R Z1359 u74 74),Z5110,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2070 112),Z5852,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2973,Z6704,Z2973,Z2973⟩⟩,⟨⟨(R Z562 u67 67),Z4232,(R Z7744 u119 119),(R Z562 u67 67)⟩,⟨(R u96 Z1561 96),Z5247,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2230,Z6066,Z2230,Z2230⟩,⟨Z3150,Z6887,Z3150,Z3150⟩⟩,⟨⟨Z738,Z4800,Z738,Z738⟩,⟨(R Z1763 u114 114),Z5456,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2349 48),Z6320,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3351,Z7153,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3420,Z7318,(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4867,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1839 u52 52),Z5507,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u48 Z2411 48),Z6384,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z269 u2 2),Z3633,(R Z7485 u119 119),(R Z269 u2 2)⟩,⟨(R (R Z1174 u19 19) u21 21),Z5022,(R (R Z1174 u19 19) u21 21),(R (R Z1174 u19 19) u21 21)⟩,⟨(R Z1974 u110 110),Z5724,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2768,Z6570,Z2768,Z2768⟩⟩,⟨⟨Z392,Z3859,(R (R Z7659 u21 21) u85 85),Z392⟩,⟨(R u96 Z1440 96),Z5144,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2128,Z5943,Z2128,Z2128⟩,⟨Z3018,Z6777,Z3018,Z3018⟩⟩,⟨⟨Z628,Z4600,Z7824,Z628⟩,⟨(R u96 Z1607 96),Z5278,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2259 48),(R Z6126 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,(R (R Z6981 u21 21) u85 85),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z146,Z3451,(R Z7352 u89 89),Z146⟩,⟨(R (R Z933 u81 81) u114 114),Z4908,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u116 Z1864 116),Z5579,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2461 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z292,Z3666,(R Z7515 u89 89),Z292⟩,⟨(R u96 Z1235 96),Z5061,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z5794,Z2007,Z2007⟩,⟨Z2797,Z6604,Z2797,Z2797⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3878,(R (R (R Z7682 u21 21) u85 85) u119 119),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R Z1490 u21 21),Z5177,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2176,Z5990,Z2176,Z2176⟩,⟨Z3052,(R (R Z6822 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z653,Z4742,Z653,Z653⟩,⟨(R u96 Z1650 96),Z5310,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2305,(R (R Z6245 u21 21) u85 85),Z2305,Z2305⟩,⟨(R Z3258 u119 119),Z7087,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z3496,(R Z7400 u89 89),Z184⟩,⟨(R u116 (R u83 Z1019 83) 116),Z4932,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1912,Z5623,Z1912,Z1912⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6486 u21 21) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩⟩,⟨⟨Z315,Z3719,Z7544,Z315⟩,⟨(R u10 Z1315 10),Z5091,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u48 Z2039 48),Z5816,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z6652,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4084,(R (R Z7708 u89 89) u119 119),(R Z538 u9 9)⟩,⟨(R u32 Z1533 32),Z5221,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2210,Z6038,Z2210,Z2210⟩,⟨(R (R Z3126 u53 53) u57 57),Z6851,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4769,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5433,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2335,Z6292,Z2335,Z2335⟩,⟨Z3321,(R Z7125 u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3572,(R (R Z7432 u21 21) u85 85),(R u65 Z221 65)⟩,⟨Z1121,Z4985,Z1121,Z1121⟩,⟨Z1943,Z5681,Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z6528 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3816,(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z348 u67 67)⟩,⟨Z1376,Z5118,Z1376,Z1376⟩,⟨(R u112 Z2076 112),Z5860,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2982,(R (R Z6719 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨(R u10 Z567 10),Z4308,(R Z7750 u119 119),(R u10 Z567 10)⟩,⟨(R u32 Z1575 32),Z5252,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2234,Z6076,Z2234,Z2234⟩,⟨Z3154,Z6898,Z3154,Z3154⟩⟩,⟨⟨Z748,Z4812,Z748,Z748⟩,⟨(R u51 Z1773 51),Z5474,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2359 48),(R Z6336 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R Z7167 u119 119),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3427,(R (R Z7334 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z883,Z4880,Z883,Z883⟩,⟨Z1845,Z5518,Z1845,Z1845⟩,⟨(R u112 Z2430 112),Z6394,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z276,Z3641,(R (R Z7502 u21 21) u85 85),Z276⟩,⟨(R u32 Z1206 32),Z5037,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1981,Z5731,Z1981,Z1981⟩,⟨Z2775,Z6576,Z2775,Z2775⟩⟩,⟨⟨Z404,Z3863,(R (R Z7664 u21 21) u85 85),Z404⟩,⟨(R u96 Z1450 96),Z5152,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2134,Z5954,Z2134,Z2134⟩,⟨Z3029,(R (R Z6794 u21 21) u85 85),Z3029,Z3029⟩⟩,⟨⟨Z638,Z4668,(R Z7850 u119 119),Z638⟩,⟨(R u32 Z1632 32),Z5286,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2273 112),Z6138,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3206,(R Z7032 u119 119),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z159,Z3456,Z7362,Z159⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4912,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1880,Z5583,Z1880,Z1880⟩,⟨(R u48 Z2467 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z296,Z3675,(R Z7527 u119 119),Z296⟩,⟨(R u96 Z1242 96),Z5065,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,Z5799,Z2018,Z2018⟩,⟨Z2840,Z6618,Z2840,Z2840⟩⟩,⟨⟨Z518,Z3882,(R (R Z7686 u21 21) u85 85),Z518⟩,⟨(R (R Z1514 u85 85) u89 89),Z5184,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6002,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R Z3078 u52 52),(R (R Z6827 u21 21) u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z659,Z4746,Z659,Z659⟩,⟨(R u96 Z1654 96),Z5362,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2310,(R Z6252 u89 89),Z2310,Z2310⟩,⟨Z3264,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3515,Z7406,(R Z188 u67 67)⟩,⟨(R u116 (R u83 Z1024 83) 116),Z4953,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1920,Z5636,Z1920,Z1920⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z6491 u21 21) u85 85),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z325,Z3739,Z7549,Z325⟩,⟨(R u10 Z1327 10),Z5097,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u48 Z2047 48),Z5831,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z6686,Z2946,Z2946⟩⟩,⟨⟨Z544,Z4148,(R Z7715 u89 89),Z544⟩,⟨(R u96 Z1547 96),Z5232,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2218,Z6046,Z2218,Z2218⟩,⟨Z3132,(R Z6859 u119 119),Z3132,Z3132⟩⟩,⟨⟨Z705,Z4775,Z705,Z705⟩,⟨Z1749,Z5437,Z1749,Z1749⟩,⟨Z2339,(R (R Z6304 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3327,Z7134,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3579,(R Z7439 u89 89),(R u65 Z233 65)⟩,⟨Z1138,Z4993,Z1138,Z1138⟩,⟨Z1950,Z5692,Z1950,Z1950⟩,⟨Z2734,Z6538,Z2734,Z2734⟩⟩,⟨⟨Z353,Z3827,(R (R Z7645 u21 21) u85 85),Z353⟩,⟨(R u83 Z1403 83),Z5126,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5864,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z6734,Z2991,Z2991⟩⟩,⟨⟨Z590,Z4492,Z7773,Z590⟩,⟨(R u32 Z1579 32),Z5258,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2238,Z6092,Z2238,Z2238⟩,⟨Z3158,(R Z6948 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z764,Z4828,Z764,Z764⟩,⟨(R u51 Z1785 51),Z5479,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2363 48),Z6346,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7293,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3433,(R (R (R Z7339 u21 21) u85 85) u119 119),(R Z87 u74 74)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4897,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1850 116),Z5555,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2434 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z283,Z3647,(R (R Z7507 u21 21) u85 85),Z283⟩,⟨(R u32 Z1215 32),Z5053,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1992,Z5744,Z1992,Z1992⟩,⟨(R Z2782 u114 114),Z6590,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z3869,(R (R (R Z7669 u21 21) u85 85) u119 119),(R u65 Z450 65)⟩,⟨(R u96 Z1458 96),Z5160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u10 Z2145 10),Z5966,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3037,Z6801,Z3037,Z3037⟩⟩,⟨⟨(R Z644 u9 9),Z4732,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1642 32),Z5293,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2280 112),(R Z6154 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,Z7058,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3463,Z7375,(R Z163 u2 2)⟩,⟨Z1001,Z4923,Z1001,Z1001⟩,⟨(R (R Z1897 u33 33) u53 53),Z5592,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2474 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z300,Z3684,Z7534,Z300⟩,⟨Z1255,Z5069,Z1255,Z1255⟩,⟨(R Z2026 u119 119),Z5807,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2866 u52 52),Z6634,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z522,Z3886,(R Z7690 u89 89),Z522⟩,⟨(R (R Z1518 u85 85) u89 89),Z5191,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2192,(R Z6016 u119 119),Z2192,Z2192⟩,⟨(R u116 Z3092 116),(R (R Z6835 u89 89) u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z666,Z4755,Z666,Z666⟩,⟨(R u96 Z1658 96),Z5418,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2314,Z6274,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7111 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3536,(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z192 u67 67)⟩,⟨(R u116 Z1031 116),Z4965,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1925,Z5646,Z1925,Z1925⟩,⟨(R u116 Z2672 116),(R Z6498 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z334,Z3758,Z7559,Z334⟩,⟨(R Z1355 u89 89),Z5104,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2061 112),Z5836,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R Z6696 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z551,Z4184,(R (R Z7728 u89 89) u119 119),Z551⟩,⟨(R u96 Z1557 96),Z5237,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2226,(R Z6058 u89 89),Z2226,Z2226⟩,⟨Z3139,Z6875,Z3139,Z3139⟩⟩,⟨⟨Z724,Z4781,Z724,Z724⟩,⟨(R Z1759 u114 114),Z5441,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2343 u110 110),Z6314,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z249,Z3614,Z7445,Z249⟩,⟨(R Z1142 u85 85),Z5001,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1956,Z5704,Z1956,Z1956⟩,⟨Z2754,Z6552,Z2754,Z2754⟩⟩,⟨⟨Z359,Z3831,(R (R Z7650 u21 21) u85 85),Z359⟩,⟨(R u32 Z1418 32),Z5133,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2112,Z5869,Z2112,Z2112⟩,⟨(R Z2997 u114 114),(R Z6744 u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4520,Z7794,(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),Z5262,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2242,Z6100,Z2242,Z2242⟩,⟨Z3175,(R (R Z6972 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z773,Z4848,Z773,Z773⟩,⟨(R (R Z1814 u67 67) u115 115),Z5493,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7306,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39178 ok39178)
