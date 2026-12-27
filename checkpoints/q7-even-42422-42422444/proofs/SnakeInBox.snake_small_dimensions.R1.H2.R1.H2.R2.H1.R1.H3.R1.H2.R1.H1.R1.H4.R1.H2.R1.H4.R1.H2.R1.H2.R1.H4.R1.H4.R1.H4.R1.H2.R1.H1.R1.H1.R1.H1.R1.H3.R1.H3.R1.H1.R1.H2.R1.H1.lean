import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35927 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3375377) (lf 9076743918260092289038) (lf 1204363)) (node (lf 11068532865974057410596) (lf 9371720687753653223440) (lf 9002920942854914785348) (lf 11068532865974057410596)) (node (lf 128107132035209) (lf 8043618180232095678508) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114587355) (lf 1157552658723962918) (lf 17114587355) (lf 17114587355))) (node (node (lf 96217938927759) (lf 3359035) (lf 127556637229126) (lf 96217938927759)) (node (lf 16376103093) (lf 7895990173451506008088) (lf 16376103093) (lf 16376103093)) (node (lf 14027448519) (lf 9298276008120105762874) (lf 14027448519) (lf 14027448519)) (node (lf 68727060930605) (lf 1157560360003092588) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 972865490711134344) (lf 3342691) (lf 9003074039953478221846) (lf 972865490711134344)) (node (lf 138001528610971) (lf 8855148809891132719132) (lf 138001528610971) (lf 138001528610971)) (node (lf 990910679573217476) (lf 1157540562082611208) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827109511255) (lf 9224119709167897591816) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122606218076303) (lf 878288799225069596) (lf 945864778902454308) (lf 122606218076303)) (node (lf 2105535) (lf 7822230222052832739358) (lf 2105535) (lf 2105535)) (node (lf 67626341195851) (lf 15839010924) (lf 67626341195851) (lf 67626341195851)) (node (lf 1144052860663513274) (lf 1107962482066227212) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 10335174682) (lf 40134926082057)) (node (lf 1450159) (lf 7600761203478323494936) (lf 9076861042636729712710) (lf 1450159)) (node (lf 981897982156300482) (lf 7896026217641687826484) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1056857) (lf 909834881834975265) (lf 1056857) (lf 1056857))) (node (node (lf 82209907429036952849072136) (lf 3260743) (lf 129757942218856) (lf 82209907429036952849072136)) (node (lf 135802102669463) (lf 7822239225953552613400) (lf 135802102669463) (lf 135802102669463)) (node (lf 7583965261) (lf 9372026965513663807564) (lf 7583965261) (lf 7583965261)) (node (lf 17114734767) (lf 9002641686692668473352) (lf 17114734767) (lf 17114734767))) (node (node (lf 102814874558611) (lf 3211639) (lf 1098962979258777626) (lf 102814874558611)) (node (lf 12685107357) (lf 8043591149838238384156) (lf 12685107357) (lf 12685107357)) (node (lf 103367511432038939215151126) (lf 76968230133772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 9076743914961557405704) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1319065) (lf 981891932828155950) (lf 1062977062656868388) (lf 1319065)) (node (lf 1613893) (lf 7822320294045380313118) (lf 1613893) (lf 1613893)) (node (lf 122610245066907) (lf 1157554856673509398) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792886373586534460) (lf 9002893890470824935436) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13624270987) (lf 3326245) (lf 15838576676) (lf 13624270987)) (node (lf 3288702993) (lf 8043492068447412797464) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849541) (lf 9150503894947532996662) (lf 121509793849541) (lf 121509793849541)) (node (lf 1777825) (lf 945864784204152902) (lf 1777825) (lf 1777825))) (node (node (lf 30238650343447) (lf 3490125) (lf 909809593067274262) (lf 30238650343447)) (node (lf 3825639449) (lf 8043681219631762702360) (lf 3825639449) (lf 3825639449)) (node (lf 50033618231379) (lf 9150666044325327929434) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 115457848393736) (lf 16175177961) (lf 16175177961))) (node (node (lf 33537051025421) (lf 3309947) (lf 9003056027753991962650) (lf 33537051025421)) (node (lf 4228243487) (lf 9371846795140289593372) (lf 4228243487) (lf 4228243487)) (node (lf 9076798002144061571222) (lf 1157562552583929868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 108861046964236) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 22542605918217) (lf 981897981551394894) (lf 9002920926362240368678) (lf 22542605918217)) (node (lf 179225630408775) (lf 9372080983420424912926) (lf 179225630408775) (lf 179225630408775)) (node (lf 8389369947) (lf 1157559254988521498) (lf 8389369947) (lf 8389369947)) (node (lf 17114816759) (lf 91268994875406) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 112711552966797) (lf 3522861) (lf 13556596786) (lf 112711552966797)) (node (lf 168228903354419) (lf 8855193843688383250456) (lf 168228903354419) (lf 168228903354419)) (node (lf 8707854109071898132620) (lf 8855337977568157040698) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 1157560357721391178) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118209782145171) (lf 3539287) (lf 7305793441184017317910) (lf 118209782145171)) (node (lf 1531963) (lf 9298239960631389061144) (lf 1531963) (lf 1531963)) (node (lf 8929206034056095482002) (lf 134151224172660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 8707556831907562078216) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 17044242358287) (lf 878285499884830736) (lf 111055640870948) (lf 17044242358287)) (node (lf 516145) (lf 9372080982320913285148) (lf 516145) (lf 516145)) (node (lf 14564384969) (lf 11141390374) (lf 14564384969) (lf 14564384969)) (node (lf 69827243630683) (lf 7305604284502109274124) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 828759099802173576) (lf 8855121781696298680336) (lf 1126008766681628722) (lf 828759099802173576)) (node (lf 57729796874249) (lf 7896107275837910876200) (lf 57729796874249) (lf 57729796874249)) (node (lf 14832738461) (lf 141301337702436) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 8707556835206096961550) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 106505) (lf 3490065) (lf 91269531746326) (lf 106505)) (node (lf 15906250925) (lf 9371900831738748370960) (lf 8707809066472044118084) (lf 15906250925)) (node (lf 8560262142083443769480) (lf 9371873825534146887724) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 14967038111) (lf 1157560355305472038) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206245908618) (lf 3350935) (lf 137452242026566) (lf 783713206245908618)) (node (lf 31339772796951) (lf 9371729699350954491928) (lf 31339772796951) (lf 31339772796951)) (node (lf 113813078204559) (lf 8855401035659521736776) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314407980) (lf 1157560360539963508) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1269787) (lf 3178861) (lf 84665751076890) (lf 1269787)) (node (lf 4094124085) (lf 6862945485923151052828) (lf 4094124085) (lf 4094124085)) (node (lf 1098999269854716100) (lf 1098966828892192776) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1684415537923154006) (lf 945830694041829384) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7010483411371519295630) (lf 954870333855924252) (lf 1126008766681628708) (lf 7010483411371519295630)) (node (lf 2105533) (lf 9150404802561591132190) (lf 2105533) (lf 2105533)) (node (lf 50033349713947) (lf 16510099574) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 9002758782482003574796) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110512261243017) (lf 3326235) (lf 115459056353306) (lf 110512261243017)) (node (lf 1433767) (lf 9371648634557661675544) (lf 1433767) (lf 1433767)) (node (lf 1679437) (lf 9150485879449511854132) (lf 1679437) (lf 1679437)) (node (lf 106390194915959185433296928) (lf 1157552660737228868) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114908697059465) (lf 3424585) (lf 135255768875116) (lf 114908697059465)) (node (lf 135801968320663) (lf 9297978751853001097240) (lf 135801968320663) (lf 135801968320663)) (node (lf 7583965201) (lf 9372026966613175435342) (lf 7583965201) (lf 7583965201)) (node (lf 17047617710) (lf 5682236760618164142088) (lf 17047617710) (lf 17047617710))) (node (node (lf 120409073885339) (lf 3342711) (lf 7748515301152875118618) (lf 120409073885339)) (node (lf 16980091061) (lf 9371765730346996776988) (lf 16980091061) (lf 16980091061)) (node (lf 135804250415255) (lf 141296639819788) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117028513516011702) (lf 9224470989938833129480) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1315079681447624741) (lf 981891933230809140) (lf 1126029657402867748) (lf 1315079681447624741)) (node (lf 5704884293) (lf 8043708244528061857822) (lf 5704884293) (lf 5704884293)) (node (lf 120410684874907) (lf 1125988427595989014) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131196) (lf 9002902897670079692812) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1155085) (lf 3260711) (lf 11140481062) (lf 1155085)) (node (lf 11879702701) (lf 9371657641756916432920) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849485) (lf 8855401025763917086774) (lf 121509793849485) (lf 121509793849485)) (node (lf 2900074) (lf 1062958370958917665) (lf 2900074) (lf 2900074))) (node (node (lf 1252030385236410391) (lf 3162451) (lf 1107967979624366102) (lf 1252030385236410391)) (node (lf 8120639513) (lf 9371846792941266337816) (lf 8120639513) (lf 8120639513)) (node (lf 185823505596499) (lf 9372063002007264231514) (lf 185823505596499) (lf 185823505596499)) (node (lf 132507057856689) (lf 135249057988616) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10478164998020239958042) (lf 3416479) (lf 9224434971037418749978) (lf 10478164998020239958042)) (node (lf 12819325103) (lf 8043735265026314502172) (lf 12819325103) (lf 12819325103)) (node (lf 1777753) (lf 1062927584633036814) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 129751768203276) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727112224777) (lf 1135023667417153620) (lf 909834881834975282) (lf 57727112224777)) (node (lf 963883583378350274) (lf 7379517376979811090472) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6241820701) (lf 17247387684) (lf 6241820701) (lf 6241820701)) (node (lf 17114783967) (lf 111060204470286) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 918828892453707914) (lf 3162419) (lf 16509747250) (lf 918828892453707914)) (node (lf 31339638579237) (lf 6420241640352802766872) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523139599) (lf 8043735281518988918842) (lf 44535523139599) (lf 44535523139599)) (node (lf 136355549880520) (lf 1157554860700041298) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 963870386017198226) (lf 3375457) (lf 9076680872263355498518) (lf 963870386017198226)) (node (lf 34638576115739) (lf 6198817663272125448220) (lf 34638576115739) (lf 34638576115739)) (node (lf 51132995625029) (lf 1157502079175065608) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407238955171892) (lf 747672307484622856) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52228882915343) (lf 878287699444989976) (lf 134148203626532) (lf 52228882915343)) (node (lf 499761) (lf 7379454321087469649950) (lf 499761) (lf 499761)) (node (lf 16711885013) (lf 13153894433) (lf 16711885013) (lf 16711885013)) (node (lf 13946306041455445885018) (lf 9002704739286475030540) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 8560118009301034123400) (lf 5829873768000938803216) (lf 1126010965704917042) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 8855355982071061905448) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376087639) (lf 134148203511841) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 882783596853886990) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 565261) (lf 3277079) (lf 111060741341206) (lf 565261)) (node (lf 130304007577741) (lf 5829873772398985314328) (lf 8707908145663846449220) (lf 130304007577741)) (node (lf 58829979639883) (lf 9371909854331165917228) (lf 58829979639883) (lf 58829979639883)) (node (lf 778333) (lf 141300532297778) (lf 778333) (lf 778333))) (node (node (lf 927837191354310794) (lf 3473729) (lf 134153975529546) (lf 927837191354310794)) (node (lf 65424633258023) (lf 7896017195049270280216) (lf 65424633258023) (lf 65424633258023)) (node (lf 14966972615) (lf 9298276015816687157320) (lf 14966972615) (lf 14966972615)) (node (lf 132507057627309) (lf 76974940848136) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50031738740763) (lf 3441009) (lf 945840589646364698) (lf 50031738740763)) (node (lf 4094074925) (lf 7895981168451274506268) (lf 4094074925) (lf 4094074925)) (node (lf 65426915254295) (lf 639588115115261964) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672243) (lf 7748515291257270468616) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8191210140627843072142) (lf 878300893987373086) (lf 1098989367538040868) (lf 8191210140627843072142)) (node (lf 1450145) (lf 7600896314765679738910) (lf 1450145) (lf 1450145)) (node (lf 104576584825608357357895706) (lf 141297310793750) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 909804095509250060) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 109962438312073) (lf 3473693) (lf 137449289236506) (lf 109962438312073)) (node (lf 105015105872015) (lf 6641539518842936737816) (lf 105015105872015) (lf 105015105872015)) (node (lf 59929625469003) (lf 9372026952319524274228) (lf 59929625469003) (lf 59929625469003)) (node (lf 2105567) (lf 1098986072023400516) (lf 2105567) (lf 2105567))) (node (node (lf 7674638256168252850316) (lf 3162443) (lf 693636808403271702) (lf 7674638256168252850316)) (node (lf 1107986675685179542) (lf 7896044216647034552344) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14027448465) (lf 9150666041026793046100) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 82472499068936) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 3449251) (lf 9002902905366661087258) (lf 120409073901723)) (node (lf 1564735) (lf 7822257242551085383708) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 945844441829752844) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 8559928838321111941132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 161631296618535) (lf 963877534855512118) (lf 891803990382493734) (lf 161631296618535)) (node (lf 954875284611965122) (lf 8043744273325080887326) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8191345281055680184474) (lf 141297579343898) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2089087) (lf 9002920912068589207564) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42334217707533) (lf 3424553) (lf 115459861659686) (lf 42334217707533)) (node (lf 11879686313) (lf 6715371531134182948888) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323533) (lf 9298140897932261146678) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642313) (lf 1157560357452955718) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 87421443301523) (lf 3293523) (lf 7748380190965030502422) (lf 87421443301523)) (node (lf 16711622839) (lf 8043708241229526974488) (lf 16711622839) (lf 16711622839)) (node (lf 120410819158163) (lf 9372081028500401651824) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 6124994647185017716744) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572230797) (lf 3539325) (lf 909818389160312868) (lf 121506572230797)) (node (lf 12819292319) (lf 9371909845535072895004) (lf 12819292319) (lf 12819292319)) (node (lf 5973401625) (lf 1107974028549603342) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 5682272791614206427148) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 89464347826477860678565896) (lf 1135039060579942512) (lf 1098986069003108402) (lf 89464347826477860678565896)) (node (lf 1646665) (lf 9371765736944066543656) (lf 1646665) (lf 1646665)) (node (lf 14832853205) (lf 141300398063652) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 134149948997646) (lf 2105473) (lf 2105473)))) (node (node (node (lf 43432789811215) (lf 3309875) (lf 115461874925636) (lf 43432789811215)) (node (lf 64324987412517) (lf 9371720692151699734552) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232104534031) (lf 9150548933142830039098) (lf 52232104534031) (lf 52232104534031)) (node (lf 1117024664621220008) (lf 1157562557281550418) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10330428900450345598984) (lf 3490145) (lf 9002902903167637831702) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 6715326497336932417564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12544308438262711230546) (lf 141296371269640) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104933028021) (lf 945830694041714696) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 52231030431767) (lf 878300893584719896) (lf 909834881834975268) (lf 52231030431767)) (node (lf 1056825) (lf 6862963501421172195358) (lf 1056825) (lf 1056825)) (node (lf 16711884953) (lf 13288874054) (lf 16711884953) (lf 16711884953)) (node (lf 13946306040904549089338) (lf 76969169682444) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 12550791307) (lf 6198817656675055681552) (lf 1126035154961088562) (lf 12550791307)) (node (lf 128107668906183) (lf 9150548923247225389096) (lf 128107668906183) (lf 128107668906183)) (node (lf 6376054863) (lf 141304022384676) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 7453232281387094294542) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2751602697) (lf 3424537) (lf 135249997512726) (lf 2751602697)) (node (lf 1360121175547961358) (lf 6715317487938654404632) (lf 9002920943954426413126) (lf 1360121175547961358)) (node (lf 1486246157188956235) (lf 9372080991117006307372) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 761945) (lf 141303082745906) (lf 761945) (lf 761945))) (node (node (lf 44531361898505) (lf 3178821) (lf 129756465823826) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 6863008534118911098904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436465229) (lf 9371909871923351961676) (lf 5436465229) (lf 5436465229)) (node (lf 131957301805228) (lf 6124949611188743929864) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 87421711769747) (lf 3539313) (lf 891797393312727066) (lf 87421711769747)) (node (lf 8389107757) (lf 6715398554930970476572) (lf 8389107757) (lf 8389107757)) (node (lf 47834326425623) (lf 17248124940) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672183) (lf 7453376393276635529224) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270361) (lf 981891931754414110) (lf 1062964968028782628) (lf 270361)) (node (lf 1614019) (lf 8855274911780210950174) (lf 1614019) (lf 1614019)) (node (lf 121510733373595) (lf 1157536164975558678) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 7453367388276404027404) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1155211) (lf 3490079) (lf 13288128548) (lf 1155211)) (node (lf 3288719405) (lf 7526983234382605828120) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 9297996782744185028662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2105565) (lf 1157562556342026308) (lf 2105565) (lf 2105565))) (node (node (lf 14161207443) (lf 3293515) (lf 747680004066017302) (lf 14161207443)) (node (lf 3825655861) (lf 9371783742546483036184) (lf 3825655861) (lf 3825655861)) (node (lf 16174948553) (lf 9298239994716249522262) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132188991536) (lf 9127215112) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 8043618172539944263818) (lf 3187075) (lf 8707809043382299934746) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 9150422815860589019164) (lf 8523341883) (lf 8523341883)) (node (lf 135804653068439) (lf 1157554856002420748) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643749955258445950812216) (lf 9395535884) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11678318759) (lf 918844288233209928) (lf 8707745999584586399782) (lf 11678318759)) (node (lf 1630279) (lf 9371927861033094037534) (lf 1630279) (lf 1630279)) (node (lf 9224371956382669815962) (lf 1157536165243994138) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889002893577470014) (lf 9224317869750525509644) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 112711552835723) (lf 3391789) (lf 135251071254566) (lf 112711552835723)) (node (lf 16174686377) (lf 7600815246673852039192) (lf 16174686377) (lf 16174686377)) (node (lf 130306960629901) (lf 9298276005921082507318) (lf 130306960629901) (lf 130306960629901)) (node (lf 1621361844068098120) (lf 1157552661139882058) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 118208171548823) (lf 3539285) (lf 909809593067388950) (lf 118208171548823)) (node (lf 12416524441) (lf 7896161310237346398232) (lf 12416524441) (lf 12416524441)) (node (lf 8929206034056162730178) (lf 88520216551438) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1126035163149394130) (lf 693629112761401352) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 990895282853224602) (lf 3441023) (lf 1107976775717404708) (lf 990895282853224602)) (node (lf 17114325151) (lf 9371927859933582409756) (lf 17114325151) (lf 17114325151)) (node (lf 8120901705) (lf 17248239642) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 7453160222693544607756) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 128105521160359) (lf 5829855753602429288464) (lf 945864778902454322) (lf 128105521160359)) (node (lf 57729796874311) (lf 9150422822457658785832) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832804045) (lf 141300800765988) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 7748308128972945932302) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1216014782356914191) (lf 3359031) (lf 135253084520516) (lf 1216014782356914191)) (node (lf 12617973941) (lf 7379481339386699038744) (lf 12617973941) (lf 12617973941)) (node (lf 12322848423588720590862) (lf 9371927876426256826426) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1941613) (lf 1157562558757945448) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 3195235) (lf 9002920917566147346454) (lf 101715094462601)) (node (lf 16845873339) (lf 7600770212876601507868) (lf 16845873339) (lf 16845873339)) (node (lf 134704470319301) (lf 882780302412906504) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004367540) (lf 747672308289945608) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 87421577519247) (lf 927848735823216664) (lf 1098986069003108388) (lf 87421577519247)) (node (lf 1564861) (lf 6862972508620426952734) (lf 1564861) (lf 1564861)) (node (lf 67626206978075) (lf 14094180434) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578857147) (lf 945832893064970252) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 12483657866) (lf 7822131135164449013776) (lf 9076689904751377694788) (lf 12483657866)) (node (lf 114912455598217) (lf 9372026945722454507560) (lf 114912455598217) (lf 114912455598217)) (node (lf 6375989279) (lf 909818394999078950) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 9002893891570336563214) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1597579) (lf 3408145) (lf 9076861011850404134926) (lf 1597579)) (node (lf 11068532865974057410572) (lf 9371765723749927010320) (lf 9076707919149887209540) (lf 11068532865974057410572)) (node (lf 128107668906121) (lf 9371846803936382615596) (lf 128107668906121) (lf 128107668906121)) (node (lf 14967070879) (lf 1157554857747251238) (lf 14967070879) (lf 14967070879))) (node (node (lf 113810124972175) (lf 3391803) (lf 129755660517446) (lf 113810124972175)) (node (lf 134153036562613) (lf 8043564126041450856472) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448463) (lf 9372062984415078187066) (lf 14027448463) (lf 14027448463)) (node (lf 62129722466349) (lf 1126029660020228204) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972878685320454294) (lf 3178857) (lf 9076861016248450646038) (lf 972878685320454294)) (node (lf 16845856923) (lf 9150296715071022415900) (lf 16845856923) (lf 16845856923)) (node (lf 1098999269854716114) (lf 1044923633363648520) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511223) (lf 882780298319118344) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 105014031999119) (lf 878304192388087836) (lf 1062958370958917668) (lf 105014031999119)) (node (lf 1548473) (lf 8043591150937750011934) (lf 1548473) (lf 1548473)) (node (lf 52232909840411) (lf 17248911468) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144052860663316666) (lf 1125976880844144652) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 92919001391241) (lf 3244315) (lf 107762474844186) (lf 92919001391241)) (node (lf 11879702695) (lf 7895909108658213191704) (lf 9224471024023693590598) (lf 11879702695)) (node (lf 927853687049044106) (lf 9150404814656219037748) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 729121) (lf 1157536168062566468) (lf 729121) (lf 729121))) (node (node (lf 82209907429036952849055752) (lf 3293511) (lf 134155988795496) (lf 82209907429036952849055752)) (node (lf 105015642742935) (lf 7896026202248525037592) (lf 105015642742935) (lf 105015642742935)) (node (lf 5436448785) (lf 9298276018015710412876) (lf 5436448785) (lf 5436448785)) (node (lf 16174932143) (lf 9076428662987640897544) (lf 16174932143) (lf 16174932143))) (node (node (lf 120407060603027) (lf 3252619) (lf 1107970178647736346) (lf 120407060603027)) (node (lf 16980091067) (lf 6863008536317934354460) (lf 16980091067) (lf 16980091067)) (node (lf 119311441748167) (lf 88520081571852) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 9224416946743304585224) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319057) (lf 878301994975412276) (lf 1108013059601661988) (lf 1319057)) (node (lf 46734412161093) (lf 8043681222930297585694) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003676356811) (lf 1098966829831716886) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067245805) (lf 9076680866765797359628) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1269899) (lf 3162407) (lf 16375513124) (lf 1269899)) (node (lf 3288670225) (lf 8855148807692109463576) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871749) (lf 9371864823832450269238) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105553) (lf 1157540566243360838) (lf 2105553) (lf 2105553))) (node (node (lf 47830836387863) (lf 3359055) (lf 945838390623109142) (lf 47830836387863)) (node (lf 8120639541) (lf 8855337958876459368472) (lf 8120639541) (lf 8120639541)) (node (lf 1522266157846528083) (lf 9298239996915272777818) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175177905) (lf 127552476479496) (lf 16175177905) (lf 16175177905))) (node (node (lf 51129237069837) (lf 3342715) (lf 9224416956638909235226) (lf 51129237069837)) (node (lf 8523341871) (lf 8043699236229295472668) (lf 8523341871) (lf 8523341871)) (node (lf 9076770979996205891734) (lf 78067741761550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554745) (lf 111060070252556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112241189) (lf 1135020368882270286) (lf 9076743931454231822374) (lf 57727112241189)) (node (lf 179226167279687) (lf 8855220874082240544808) (lf 179226167279687) (lf 179226167279687)) (node (lf 6241869853) (lf 1157560354500165658) (lf 6241869853) (lf 6241869853)) (node (lf 17114816735) (lf 9529868302) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 774704907479523466) (lf 3359023) (lf 14093533234) (lf 774704907479523466)) (node (lf 168229171789875) (lf 9150341748868272947224) (lf 168229171789875) (lf 168229171789875)) (node (lf 8707854107422429315212) (lf 8043699252721969889338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 1126010968322555978) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118209782210711) (lf 3359067) (lf 7453367393773962166294) (lf 118209782210711)) (node (lf 33539064487963) (lf 9372026936926361485336) (lf 33539064487963) (lf 33539064487963)) (node (lf 1744981) (lf 141303753916449) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 9002704737087451774984) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696870935) (lf 878288798419763216) (lf 115454224252964) (lf 34636696870935)) (node (lf 516129) (lf 6641584558137745408030) (lf 516129) (lf 516129)) (node (lf 16711885015) (lf 17248337958) (lf 16711885015) (lf 16711885015)) (node (lf 69827243630651) (lf 7453178237092054122508) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1044936280432255142) (lf 9150269686876188377104) (lf 945866977925742642) (lf 1044936280432255142)) (node (lf 99135164195684672269221896) (lf 9150485872852442087464) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980353181) (lf 127550328438817) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 9076491716680959082510) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 303113) (lf 3522833) (lf 10066739222) (lf 303113)) (node (lf 12684992653) (lf 9371909838938003128336) (lf 9002956971651933814852) (lf 12684992653)) (node (lf 8560262142083443753096) (lf 7896161321232462676012) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114587343) (lf 1125991174495322145) (lf 17114587343) (lf 17114587343))) (node (node (lf 927828394321764490) (lf 3375425) (lf 115462277578826) (lf 927828394321764490)) (node (lf 34638307680295) (lf 6715425574329711493144) (lf 34638307680295) (lf 34638307680295)) (node (lf 14966972619) (lf 9150548940839411433544) (lf 14966972619) (lf 14966972619)) (node (lf 13429734148749316948012) (lf 1157562559563251828) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 32437673631771) (lf 3244397) (lf 882790193923653658) (lf 32437673631771)) (node (lf 4094124077) (lf 7379454319987958022172) (lf 4094124077) (lf 4094124077)) (node (lf 1761367) (lf 1157560353292206088) (lf 1761367) (lf 1761367)) (node (lf 1684415537923153974) (lf 1044909887320375304) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 8191075032088930599054) (lf 963877533110681628) (lf 945866977925742628) (lf 8191075032088930599054)) (node (lf 1515697) (lf 9371765731446508404766) (lf 1515697) (lf 1515697)) (node (lf 67626072694811) (lf 17248993398) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084845) (lf 9224119711366920847372) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 92369178460297) (lf 3375389) (lf 127553684439066) (lf 92369178460297)) (node (lf 12819226767) (lf 6198817661073102192664) (lf 12819226767) (lf 12819226767)) (node (lf 59928820162635) (lf 9371864822732938641460) (lf 59928820162635) (lf 59928820162635)) (node (lf 1827037) (lf 1062957271447273505) (lf 1827037) (lf 1827037))) (node (node (lf 97316510998665) (lf 3457353) (lf 137454792163436) (lf 97316510998665)) (node (lf 855785096552431766) (lf 9371765728147973521432) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14027448525) (lf 9372081009808703979598) (lf 14027448525) (lf 14027448525)) (node (lf 16107815086) (lf 639585916293333000) (lf 16107815086) (lf 16107815086))) (node (node (lf 102815008776339) (lf 3375481) (lf 9224254827052323602458) (lf 102815008776339)) (node (lf 12684992669) (lf 7379535384781250838556) (lf 12684992669) (lf 12684992669)) (node (lf 122609976631495) (lf 882794047046451212) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371592886) (lf 78074720927756) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1368103) (lf 1116999922052169780) (lf 1126034055449444388) (lf 1368103)) (node (lf 1459212463857270853) (lf 8043735266125826129950) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003407855771) (lf 141297579229210) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345000124) (lf 9076689873965052117004) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 3020038157) (lf 3309863) (lf 107763280150566) (lf 3020038157)) (node (lf 11879702697) (lf 6346436649659320827928) (lf 11879702697) (lf 11879702697)) (node (lf 130305886871693) (lf 9150548930943806783542) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990851) (lf 1062958374515998790) (lf 1990851) (lf 1990851))) (node (node (lf 1252047977422454807) (lf 3195219) (lf 1125982378402283542) (lf 1252047977422454807)) (node (lf 12416639157) (lf 9371864807339775852568) (lf 12416639157) (lf 12416639157)) (node (lf 120410953392339) (lf 9372081016405773746266) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818463007429755056) (lf 137448081276936) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 85837127663781805736280076) (lf 3441021) (lf 91262820859940) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 9371900838335818137628) (lf 12819325087) (lf 12819325087)) (node (lf 5973401685) (lf 1062938032275816462) (lf 5973401685) (lf 5973401685)) (node (lf 136905641238713) (lf 134149814779916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727649128457) (lf 1135024766928781398) (lf 945863679390810162) (lf 57727649128457)) (node (lf 113263121064130) (lf 7896026211044618059816) (lf 113263121064130) (lf 113263121064130)) (node (lf 8389369933) (lf 107756703219745) (lf 8389369933) (lf 8389369933)) (node (lf 17114783935) (lf 115458251046926) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 918828892453732493) (lf 3195187) (lf 16778215474) (lf 918828892453732493)) (node (lf 64325255864371) (lf 7379472332187444281368) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523106831) (lf 8855392020763685584954) (lf 44535523106831) (lf 44535523106831)) (node (lf 136355549880488) (lf 1157559258746617938) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 963870386419859607) (lf 3408225) (lf 9224254824853300346902) (lf 963870386419859607)) (node (lf 67624193450035) (lf 6346391615862070296604) (lf 67624193450035) (lf 67624193450035)) (node (lf 64327672045651) (lf 10805641224) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 74770146426888) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 52231030431771) (lf 878288798956634136) (lf 135247849472036) (lf 52231030431771)) (node (lf 499745) (lf 7822176178857304195102) (lf 499745) (lf 499745)) (node (lf 14564368537) (lf 13154656324) (lf 14564368537) (lf 14564368537)) (node (lf 13946306041455445884986) (lf 9076491715581447454732) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1044936280432255112) (lf 6862891436130552741904) (lf 1108000964973576242) (lf 1044936280432255112)) (node (lf 119310502125765) (lf 9150503887250951602216) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376087631) (lf 141303753916452) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 891790796242845710) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 565285) (lf 3293463) (lf 115458787917846) (lf 565285)) (node (lf 130304812884109) (lf 6198808653873847435288) (lf 9076861041537218084932) (lf 130304812884109)) (node (lf 12175328519692063703115) (lf 8855419034664868462636) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 778329) (lf 141300800766002) (lf 778329) (lf 778329))) (node (node (lf 1187857) (lf 3506497) (lf 135253487173706) (lf 1187857)) (node (lf 65424633258007) (lf 8043591147639215128600) (lf 65424633258007) (lf 65424633258007)) (node (lf 13893165199) (lf 9372062992111659581512) (lf 13893165199) (lf 13893165199)) (node (lf 139104127393965) (lf 5534653800828964536328) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1270046982769180699) (lf 3457393) (lf 1062934181702828058) (lf 1270046982769180699)) (node (lf 4094074909) (lf 8043555121041219354652) (lf 4094074909) (lf 4094074909)) (node (lf 65427317907539) (lf 639588121557712908) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775538391) (lf 8707745983091911983112) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1318945) (lf 878304192522305566) (lf 1107996566926999588) (lf 1318945)) (node (lf 2105521) (lf 7822257243650597011486) (lf 2105521) (lf 2105521)) (node (lf 121510733439179) (lf 1157516373765963798) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 945832893065084940) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 900812294652559497) (lf 3490077) (lf 11140382756) (lf 900812294652559497)) (node (lf 12819226791) (lf 6715326495137909162008) (lf 12819226791) (lf 12819226791)) (node (lf 59928551710733) (lf 9372080995515052818484) (lf 59928551710733) (lf 59928551710733)) (node (lf 1826977) (lf 1157559257807093828) (lf 1826977) (lf 1826977))) (node (node (lf 7674638256168252850312) (lf 3195211) (lf 693636809342795798) (lf 7674638256168252850312)) (node (lf 9076653869361651826838) (lf 8043618169236979400728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027432137) (lf 9372026969911710318676) (lf 14027432137) (lf 14027432137)) (node (lf 62129722695729) (lf 84671522357256) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6862900449933387776138) (lf 3473785) (lf 9076689881661633511450) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 7896044218846057807900) (lf 4228341815) (lf 4228341815)) (node (lf 135804116164759) (lf 1157540562351046668) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393817) (lf 9076437672385918910476) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 161631833489447) (lf 981891933365026870) (lf 945847186716246054) (lf 161631833489447)) (node (lf 112163609419970) (lf 8855419026968287068190) (lf 112163609419970) (lf 112163609419970)) (node (lf 9224371956933029675162) (lf 1157532866709061658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243728991) (lf 9076707888363561631756) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 42334217805837) (lf 3457321) (lf 127554489745446) (lf 42334217805837)) (node (lf 11879686289) (lf 6862945483724127797272) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 9150666024534118629430) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642281) (lf 1157562556476244038) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 100615582834835) (lf 3342675) (lf 8707610882799672016918) (lf 100615582834835)) (node (lf 12416622761) (lf 9150512885654113337368) (lf 12416622761) (lf 12416622761)) (node (lf 133604958691475) (lf 9372081032898448162936) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846348531) (lf 9076473698983914684424) (lf 16846348531) (lf 16846348531))) (node (node (lf 121508719730843) (lf 3359103) (lf 945847186716147748) (lf 121508719730843)) (node (lf 17114325175) (lf 8855419025868775440412) (lf 17114325175) (lf 17114325175)) (node (lf 5973385289) (lf 1125988427059118094) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 675616912335618060) (lf 2056315) (lf 2056315))) (node (node (lf 97318121824393) (lf 1144046259834699888) (lf 1107993268392067122) (lf 97318121824393)) (node (lf 48933166964805) (lf 7379535391378320605224) (lf 48933166964805) (lf 48933166964805)) (node (lf 14832853197) (lf 108862456250404) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 135249460641806) (lf 1056895) (lf 1056895)))) (node (node (node (lf 43433863553039) (lf 3326259) (lf 127556503011396) (lf 43433863553039)) (node (lf 11363464596172608782372) (lf 6641611576436974796824) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232104501263) (lf 8855419042361449857082) (lf 52232104501263) (lf 52232104501263)) (node (lf 8255283307) (lf 1157554862176436328) (lf 8255283307) (lf 8255283307))) (node (node (lf 10330573028833030774806) (lf 3514795) (lf 9076689879462610255894) (lf 10330573028833030774806)) (node (lf 11585104751533025091610) (lf 6862900449926877265948) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12544308438262711230532) (lf 1157516372826439688) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905641074869) (lf 1062924286098178056) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86441664369572614550798358) (lf 878301993096364056) (lf 945863679390810148) (lf 86441664369572614550798358)) (node (lf 401441) (lf 7822194193255813709854) (lf 401441) (lf 401441)) (node (lf 1794139) (lf 17248600134) (lf 1794139) (lf 1794139)) (node (lf 140204713140467) (lf 882782497342259212) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 102266259734666) (lf 6346391609265000529936) (lf 7453376426261984362564) (lf 102266259734666)) (node (lf 119310502125705) (lf 9298140890235679752232) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523604055) (lf 141298384650278) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 882783596854001678) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 4899086345) (lf 3473689) (lf 137449020801046) (lf 4899086345)) (node (lf 11142112670088899641358) (lf 6862891440528599253016) (lf 9076707920249398837318) (lf 11142112670088899641358)) (node (lf 1486246157188972619) (lf 8043618181331607306286) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 761937) (lf 141303619682354) (lf 761937) (lf 761937))) (node (node (lf 44531361882121) (lf 3162439) (lf 134154512400466) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 7379517368183718068248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436465225) (lf 8855419052257054507084) (lf 5436465225) (lf 5436465225)) (node (lf 138554371571884) (lf 630578717978099720) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 87421711769739) (lf 3178869) (lf 945840589646479386) (lf 87421711769739)) (node (lf 8389107741) (lf 6862972507520915324956) (lf 8389107741) (lf 8389107741)) (node (lf 65426781003799) (lf 1157507577001721868) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775308983) (lf 7748524298456525225992) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270353) (lf 963877533915988008) (lf 1098993765584617508) (lf 270353)) (node (lf 1630403) (lf 9150422816960100646942) (lf 1630403) (lf 1630403)) (node (lf 138003542139035) (lf 1157540563022135318) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419772) (lf 7748515293456293724172) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13624254603) (lf 3522847) (lf 13556596772) (lf 13624254603)) (node (lf 3288719401) (lf 7600770210677578252312) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114897932) (lf 8855337975369133785142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1810593) (lf 909835981346619425) (lf 1810593) (lf 1810593))) (node (node (lf 14161240211) (lf 3342667) (lf 82466727821334) (lf 14161240211)) (node (lf 3825655833) (lf 7600959361861928157208) (lf 3825655833) (lf 3825655833)) (node (lf 14027399313) (lf 9372026971011221946454) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132188794928) (lf 107761266884616) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 8043618171440365453450) (lf 3219847) (lf 9002956948562189631514) (lf 8043618171440365453450)) (node (lf 4228309039) (lf 9297996768450533867548) (lf 4228309039) (lf 4228309039)) (node (lf 135804116066455) (lf 1098966829160628236) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445145505848) (lf 91268860657676) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12215189671) (lf 981894683016511560) (lf 9002893904764476096550) (lf 12215189671)) (node (lf 47834058006599) (lf 9298239963929923944478) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810525) (lf 1157540563290570778) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 82472901722126) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 95118293082253) (lf 3440941) (lf 137450094542886) (lf 95118293082253)) (node (lf 16174686353) (lf 7822176175558769311768) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898132676) (lf 9372062982216054931510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621361844068098088) (lf 1062960569982205985) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 118209782161559) (lf 3359063) (lf 945838390623223830) (lf 118209782161559)) (node (lf 16711622825) (lf 9150548914451132366872) (lf 16711622825) (lf 16711622825)) (node (lf 8043744303020015894674) (lf 141300398063649) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 7305604282303086018568) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615939724) (lf 3473791) (lf 1125991174495322148) (lf 8117414157133615939724)) (node (lf 9371806279240076607646) (lf 9298239962830412316700) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 5973286937) (lf 294945) (lf 5973286937) (lf 5973286937)) (node (lf 68727732002907) (lf 9224047653772882788364) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 128104447402121) (lf 6198790635077291409424) (lf 1062958370958917682) (lf 128104447402121)) (node (lf 57730333745223) (lf 9297996775047603634216) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980353237) (lf 115454224138273) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 8707538820807587446798) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1216014783430656015) (lf 3424567) (lf 137452107808836) (lf 1216014783430656015)) (node (lf 134153036562613) (lf 7527055291976643887128) (lf 134153036562613) (lf 134153036562613)) (node (lf 114912858300615) (lf 9150666026733141884986) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930667) (lf 1099008062255956076) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 119307280507017) (lf 3228003) (lf 9076707893861119770646) (lf 119307280507017)) (node (lf 138001394393243) (lf 7822131141761518780444) (lf 138001394393243) (lf 138001394393243)) (node (lf 134704738771141) (lf 1157532865501102088) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 7231871349203642138632) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 105014032031895) (lf 963877532842246168) (lf 1107993268392067108) (lf 105014032031895)) (node (lf 1564857) (lf 7379481342685233922078) (lf 1564857) (lf 1564857)) (node (lf 52232909905995) (lf 17248698450) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578660539) (lf 1044912086343516172) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12483674250) (lf 8043492064049366286352) (lf 9224263857341322543172) (lf 12483674250)) (node (lf 128107668906181) (lf 9298275998224501112872) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523603999) (lf 1157536166049300518) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 9224254820455253835790) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1597587) (lf 3440913) (lf 84672461881366) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 8043618164838932889616) (lf 9224281871739832057924) (lf 90673421238059478307602444)) (node (lf 8560262142083443769540) (lf 9150503889449974857772) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14967038159) (lf 1098969576328445985) (lf 14967038159) (lf 14967038159))) (node (node (lf 113811198713999) (lf 3473723) (lf 134153707094086) (lf 113811198713999)) (node (lf 1499191) (lf 9150368770466037219352) (lf 1499191) (lf 1499191)) (node (lf 122609439695047) (lf 9372080998813587701818) (lf 122609439695047) (lf 122609439695047)) (node (lf 68726792233005) (lf 1157562559026380908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7969822190145161576584) (lf 3211625) (lf 9224480004834669281302) (lf 7969822190145161576584)) (node (lf 1126004373065261210) (lf 9297870667660967264284) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1098997070630109380) (lf 1157552656710696968) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440148023) (lf 891787497708077064) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122606218043535) (lf 900827138327379996) (lf 1098987168514752548) (lf 122606218043535)) (node (lf 1548465) (lf 6863008537417445982238) (lf 1548465) (lf 1548465)) (node (lf 67626341195803) (lf 16375513121) (lf 67626341195803) (lf 67626341195803)) (node (lf 1135045111048782010) (lf 7231871351402665394188) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 110511187435657) (lf 3277083) (lf 108861986488346) (lf 110511187435657)) (node (lf 12819226791) (lf 8043483061248158040088) (lf 9076843034835289964626) (lf 12819226791)) (node (lf 981896882577490058) (lf 9371765743541136310324) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1056849) (lf 1157540566109143108) (lf 1056849) (lf 1056849))) (node (node (lf 79724190736521) (lf 3342663) (lf 135255500439656) (lf 79724190736521)) (node (lf 135802505322663) (lf 8043600154838469885976) (lf 135802505322663) (lf 135802505322663)) (node (lf 7583965257) (lf 9372062994310682837068) (lf 7583965257) (lf 7583965257)) (node (lf 17114456239) (lf 9224002615577585745928) (lf 17114456239) (lf 17114456239))) (node (node (lf 102814874558603) (lf 3277175) (lf 1125984577425653786) (lf 102814874558603)) (node (lf 12685058221) (lf 8043600157037493141532) (lf 12685058221) (lf 12685058221)) (node (lf 135804250415303) (lf 141296639705100) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371822294) (lf 9076861008551869251592) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 29140078370853) (lf 954870335466537012) (lf 1126027458379579428) (lf 29140078370853)) (node (lf 5167980613) (lf 9371846796239801221150) (lf 5167980613) (lf 5167980613)) (node (lf 122610245001371) (lf 1157559254720086038) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067245789) (lf 9224254819355742208012) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13624369291) (lf 3211559) (lf 16509747236) (lf 13624369291)) (node (lf 7583703081) (lf 9150296712871999160344) (lf 7583703081) (lf 7583703081)) (node (lf 112713566560397) (lf 9150539923744552026166) (lf 112713566560397) (lf 112713566560397)) (node (lf 1712289) (lf 1044943972181000225) (lf 1712289) (lf 1712289))) (node (node (lf 47832447000599) (lf 3457359) (lf 1044917583901655062) (lf 47832447000599)) (node (lf 3825541145) (lf 9150485864056349065240) (lf 3825541145) (lf 3825541145)) (node (lf 185823237144659) (lf 9372026973210245202010) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175145169) (lf 129751499767816) (lf 16175145169) (lf 16175145169))) (node (node (lf 10478020867438799962124) (lf 3375485) (lf 9003074042152501477402) (lf 10478020867438799962124)) (node (lf 8523341855) (lf 9371864809538799108124) (lf 8523341855) (lf 8523341855)) (node (lf 9076798002144061472918) (lf 1157516373229092878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456441) (lf 115458116829196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727649128487) (lf 1080980471888609364) (lf 9224434977634488516646) (lf 57727649128487)) (node (lf 179226167328839) (lf 7379508369780556333096) (lf 179226167328839) (lf 179226167328839)) (node (lf 6241820749) (lf 1157562553523453978) (lf 6241820749) (lf 6241820749)) (node (lf 17114816703) (lf 107761669537806) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 918820095555379338) (lf 3457327) (lf 15570108466) (lf 918820095555379338)) (node (lf 168229171806259) (lf 9297915701458217795608) (lf 168229171806259) (lf 168229171806259)) (node (lf 8707854109071898083468) (lf 9371864826031473524794) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789159081) (lf 1157562556744679498) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 819742003801809042) (lf 3391835) (lf 7748515298953851863062) (lf 819742003801809042)) (node (lf 67624059232307) (lf 9372062965723380514840) (lf 67624059232307) (lf 67624059232307)) (node (lf 48933972369477) (lf 141304022384673) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407239156768820) (lf 9076491713382424199176) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 52228882915351) (lf 954870333050617872) (lf 127550328553508) (lf 52228882915351)) (node (lf 1056831) (lf 6715371534432717832222) (lf 1056831) (lf 1056831)) (node (lf 14564384921) (lf 1318962) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 7748326142271943819276) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1044931881915957384) (lf 9297843639466133225488) (lf 1062960569982206002) (lf 1044931881915957384)) (node (lf 99135754527527676485877768) (lf 9298059825442386935848) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9298154428528259072156) (lf 141302814277668) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3219847) (lf 747675606019506190) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 565257) (lf 3211543) (lf 107762206408726) (lf 565257)) (node (lf 15906349229) (lf 9372026932528314974224) (lf 9076743947946906239044) (lf 15906349229)) (node (lf 1663051) (lf 9371900847131911159852) (lf 1663051) (lf 1663051)) (node (lf 14966972575) (lf 1157562554328760358) (lf 14966972575) (lf 14966972575))) (node (node (lf 927837190414786698) (lf 3408193) (lf 127556905664586) (lf 927837190414786698)) (node (lf 65425170161715) (lf 7379508360984463310872) (lf 65425170161715) (lf 65425170161715)) (node (lf 122609439694991) (lf 9298239987019668127816) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091597) (lf 1157562559697469558) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50029859676187) (lf 3285391) (lf 891797393312612378) (lf 50029859676187)) (node (lf 4094124061) (lf 8043537106642709839900) (lf 4094124061) (lf 4094124061)) (node (lf 48934106587207) (lf 1125988426656464904) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684412239320891446) (lf 1107960283043086344) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8191210140627843104918) (lf 981891931620196380) (lf 1044946171204288548) (lf 8191210140627843104918)) (node (lf 1515681) (lf 7379535385880762466334) (lf 1515681) (lf 1515681)) (node (lf 67626072629275) (lf 16778535034) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084829) (lf 882782497342373900) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 109961364504713) (lf 3391773) (lf 134150754304026) (lf 109961364504713)) (node (lf 1564847) (lf 6346391613663047041048) (lf 1564847) (lf 1564847)) (node (lf 59928551710789) (lf 8855419039062914973748) (lf 59928551710789) (lf 59928551710789)) (node (lf 1827033) (lf 1157554859760517188) (lf 1827033) (lf 1827033))) (node (node (lf 114908697043081) (lf 3490121) (lf 137455329034356) (lf 114908697043081)) (node (lf 1107989974287311014) (lf 7379535382582227583000) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027448521) (lf 8855401042256591503444) (lf 14027448521) (lf 14027448521)) (node (lf 139654084542638) (lf 7231763262812585050120) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 120407194820755) (lf 3408249) (lf 7748524308352129875994) (lf 120407194820755)) (node (lf 16980091053) (lf 7527109337371195686940) (lf 16980091053) (lf 16980091053)) (node (lf 122609976631447) (lf 1157532865769537548) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144050111280234678) (lf 5682236762817187397644) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30239724216359) (lf 1135014320561684532) (lf 1126035154961088548) (lf 30239724216359)) (node (lf 117111747322053) (lf 9150539910550412492830) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003407790235) (lf 747686059164614682) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513899808129212) (lf 7748542315054057996300) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 24740957921293) (lf 3326247) (lf 108862791794726) (lf 24740957921293)) (node (lf 11879702673) (lf 6420223625954293252120) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323589) (lf 9298122883533751631926) (lf 130306155323589) (lf 130306155323589)) (node (lf 1982658) (lf 1157554859894734918) (lf 1982658) (lf 1982658))) (node (node (lf 1252047979033067543) (lf 3227987) (lf 7231871356900223533078) (lf 1252047979033067543)) (node (lf 12416639145) (lf 7822347312344609701912) (lf 12416639145) (lf 12416639145)) (node (lf 118211795902611) (lf 9298276037806919712880) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 5682272789415183171592) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020239958028) (lf 3473789) (lf 882796790993436708) (lf 10478164998020239958028)) (node (lf 17114325179) (lf 8043744272225569259548) (lf 17114325179) (lf 17114325179)) (node (lf 5973401673) (lf 1098966829294845966) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 135249326424076) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 89462576903014139050622984) (lf 1144034165206794330) (lf 1044942872669356082) (lf 89462576903014139050622984)) (node (lf 117661167575234) (lf 8855256902879259574312) (lf 117661167575234) (lf 117661167575234)) (node (lf 6241755165) (lf 107762944606244) (lf 6241755165) (lf 6241755165)) (node (lf 140204310257855) (lf 127552879132686) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1171471) (lf 3227955) (lf 108864805060676) (lf 1171471)) (node (lf 33538661834789) (lf 7600833261072361553944) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232104534087) (lf 8043744288718243676218) (lf 52232104534087) (lf 52232104534087)) (node (lf 131957033337000) (lf 1157560358258262098) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 963870386419851410) (lf 3440993) (lf 7453376400973216923670) (lf 963870386419851410)) (node (lf 67624193450011) (lf 6420178592157042720796) (lf 67624193450011) (lf 67624193450011)) (node (lf 64327135158341) (lf 1157507576733286408) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 891787497707962376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 34636696838159) (lf 878294296514854936) (lf 137447141163044) (lf 34636696838159)) (node (lf 466993) (lf 8043537107742221467678) (lf 466993) (lf 466993)) (node (lf 16711885001) (lf 17248583748) (lf 16711885001) (lf 16711885001)) (node (lf 13946306041455445753914) (lf 9224065668171392303116) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 12550791341) (lf 8043483056850111528976) (lf 1126015363751493682) (lf 12550791341)) (node (lf 128106595147973) (lf 9371864816135868874792) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523604059) (lf 137447141048353) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 909805195020763150) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1122313) (lf 3326231) (lf 127553416003606) (lf 1122313)) (node (lf 1062952877965025420) (lf 6420169582758764707864) (lf 9076897070334237114436) (lf 1062952877965025420)) (node (lf 1486237360290627659) (lf 9372026947921477763116) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 778321) (lf 141301337702450) (lf 778321) (lf 778321))) (node (node (lf 26939175854093) (lf 3522881) (lf 137452510462026) (lf 26939175854093)) (node (lf 65425170161687) (lf 9150395792063801491480) (lf 65425170161687) (lf 65425170161687)) (node (lf 14966972559) (lf 9372081006510169096264) (lf 14966972559) (lf 14966972559)) (node (lf 138554573168844) (lf 5682227753418909384712) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1270064576834273307) (lf 3482023) (lf 1107970178647621658) (lf 1270064576834273307)) (node (lf 8389107765) (lf 9297933718055750565916) (lf 8389107765) (lf 8389107765)) (node (lf 52232641470487) (lf 10805673996) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775538359) (lf 9002893888271801679880) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 270367) (lf 900827138461597726) (lf 1126010965704917028) (lf 270367)) (node (lf 2105505) (lf 7896044219945569435678) (lf 2105505) (lf 2105505)) (node (lf 138003542139091) (lf 141297310908438) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 1125976880844259340) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9597722763) (lf 3359007) (lf 409636) (lf 9597722763)) (node (lf 11745419407) (lf 6862900447727854010392) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 8043618185729653817398) (lf 59928551661581) (lf 59928551661581)) (node (lf 1810649) (lf 1107993268392067105) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252833928) (lf 3244363) (lf 7305604289999667413014) (lf 7674638256168252833928)) (node (lf 1107989974220062870) (lf 9150422813661565763608) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16174948557) (lf 8855419057754612645974) (lf 16174948557) (lf 16174948557)) (node (lf 62129722499121) (lf 9127100424) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8043492070650799079562) (lf 3506553) (lf 9224263834251578359834) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 8043618171436002656284) (lf 4228341807) (lf 4228341807)) (node (lf 135804653068487) (lf 1157552656979132428) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393785) (lf 82472767504396) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 161631833538599) (lf 1144021519950659638) (lf 7748515307749944885286) (lf 161631833538599)) (node (lf 116561655931074) (lf 9150566932148176764958) (lf 116561655931074) (lf 116561655931074)) (node (lf 9224371956933029609626) (lf 1157533966220705818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243728959) (lf 9224281840953506480140) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 112709673787531) (lf 3506473) (lf 129753513033766) (lf 112709673787531)) (node (lf 16174686381) (lf 7379454317788934766616) (lf 16174686381) (lf 16174686381)) (node (lf 121509793800333) (lf 9298239977124063477814) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129453998121) (lf 1157540566511796298) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118207768879251) (lf 3391829) (lf 882787994900512790) (lf 118207768879251)) (node (lf 12416622745) (lf 9298086838244058185752) (lf 12416622745) (lf 12416622745)) (node (lf 133605361377491) (lf 88519813898248) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 9224047651573859532808) (lf 16577880275) (lf 16577880275))) (node (node (lf 846764701413228684) (lf 3383707) (lf 1062940778772611108) (lf 846764701413228684)) (node (lf 12819226783) (lf 9150566931048665137180) (lf 12819226783) (lf 12819226783)) (node (lf 8120901717) (lf 17248206870) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979499) (lf 6124994649384040972300) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 128104984289447) (lf 1144052856904466556) (lf 1126007667169984562) (lf 128104984289447)) (node (lf 57729259987013) (lf 8043618178033072422952) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980353243) (lf 111055640756257) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 137448483930126) (lf 1056893) (lf 1056893)))) (node (node (node (lf 43433863667727) (lf 3391797) (lf 129755526299716) (lf 43433863667727)) (node (lf 11363716799950966136882) (lf 6715398552731947221016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 100948774286038799349235726) (lf 9150566947541339553850) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742795) (lf 1157560359734657128) (lf 7315742795) (lf 7315742795))) (node (node (lf 84628054252200188107210760) (lf 3539297) (lf 7748542320551616135190) (lf 84628054252200188107210760)) (node (lf 11585104750433446281242) (lf 7379409283991684235292) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 119311307530437) (lf 882780298318979080) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982863572) (lf 1098953083654012936) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86441664369572614550798350) (lf 900827138058944536) (lf 1044942872669356068) (lf 86441664369572614550798350)) (node (lf 1056817) (lf 8043555122140730982430) (lf 1056817) (lf 1056817)) (node (lf 51133398278219) (lf 13557309514) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067229371) (lf 891789696731217932) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 12483674284) (lf 6641539514444890226704) (lf 7748524331441874059332) (lf 12483674284)) (node (lf 128106595147913) (lf 9371927866530652176424) (lf 128106595147913) (lf 128106595147913)) (node (lf 6376054815) (lf 1157532867514368038) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 1062927584633176078) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 22541666230281) (lf 3490073) (lf 10335059994) (lf 22541666230281)) (node (lf 11879702695) (lf 7379400274593406222360) (lf 9076743949046417866822) (lf 11879702695)) (node (lf 120410416455883) (lf 9297996778346138517550) (lf 120410416455883) (lf 120410416455883)) (node (lf 1056861) (lf 141303753916466) (lf 1056861) (lf 1056861))) (node (node (lf 44533509398537) (lf 3211591) (lf 135254024044626) (lf 44533509398537)) (node (lf 101717107859607) (lf 7527091320773662916632) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436465169) (lf 9371927886321861476428) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399170220) (lf 7453115184498247565320) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 102815008792731) (lf 3277173) (lf 1044919782925025306) (lf 102815008792731)) (node (lf 12685107381) (lf 8043564128240474112028) (lf 12685107381) (lf 12685107381)) (node (lf 65427317907479) (lf 725164211797442572) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310421719) (lf 8560199052099731406856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319071) (lf 981891932425502760) (lf 1108000964973576228) (lf 1319071)) (node (lf 1663171) (lf 9297996769550045495326) (lf 1663171) (lf 1663171)) (node (lf 122610245066955) (lf 1157552657650221078) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672658288700) (lf 8560172032700990390284) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10403045515) (lf 3178789) (lf 14093533220) (lf 10403045515)) (node (lf 3288719377) (lf 7822131139562495524888) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 9150485880549023481910) (lf 114912724082885) (lf 114912724082885)) (node (lf 1777873) (lf 909835987185123398) (lf 1777873) (lf 1777873))) (node (node (lf 115459056910483) (lf 3391821) (lf 882787994900398102) (lf 115459056910483)) (node (lf 8120639543) (lf 7822320290746845429784) (lf 8120639543) (lf 8120639543)) (node (lf 16174948497) (lf 9298276023513268551766) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161131920359472) (lf 108860778528776) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 8043618172539877081226) (lf 3244411) (lf 9076743924857162055706) (lf 8043618172539877081226)) (node (lf 4228309023) (lf 9371783744745506291740) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061571270) (lf 1157560353560641548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 9395650572) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12215238823) (lf 1135017070347386952) (lf 9076680881059448520742) (lf 12215238823)) (node (lf 1468220762757857351) (lf 9372026940224896368670) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6241869909) (lf 1157552657918656538) (lf 6241869909) (lf 6241869909)) (node (lf 14093889002893577273406) (lf 84671925010446) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 112710479126669) (lf 3457325) (lf 13153894450) (lf 112710479126669)) (node (lf 8855234388183685070992) (lf 7895963151853741735960) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8117504253868195217548) (lf 9372080996614564446262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621357445551554600) (lf 1157554860163170378) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 100615985488019) (lf 3424599) (lf 1107967979624480790) (lf 100615985488019)) (node (lf 16711622809) (lf 9371909843336049639448) (lf 16711622809) (lf 16711622809)) (node (lf 8929188018558074372242) (lf 141300800765985) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 7748326140072920563720) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 990895282853224588) (lf 3506559) (lf 107756703334436) (lf 990895282853224588)) (node (lf 516157) (lf 9372026939125384740892) (lf 516157) (lf 516157)) (node (lf 8120901657) (lf 1318948) (lf 8120901657) (lf 8120901657)) (node (lf 68727732002875) (lf 693631310845132812) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 128104984289417) (lf 6346364587667236257808) (lf 1098987168514752562) (lf 128104984289417)) (node (lf 57729259986953) (lf 9371783751342576058408) (lf 57729259986953) (lf 57729259986953)) (node (lf 14832803997) (lf 115459526115364) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 9076473702282449567758) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1216014783430770703) (lf 3506487) (lf 111063962566726) (lf 1216014783430770703)) (node (lf 134153036562613) (lf 7600842268271616311320) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448523) (lf 9298239979323086733370) (lf 14027448523) (lf 14027448523)) (node (lf 62129722712109) (lf 1157559260491448428) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 119309428007049) (lf 3260771) (lf 8707809041183276679190) (lf 119309428007049)) (node (lf 12819325083) (lf 7895918118056491204636) (lf 12819325083) (lf 12819325083)) (node (lf 134705007206597) (lf 891801246032773128) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982617780) (lf 7453232278088559411208) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 122606218076311) (lf 981891931351760920) (lf 1126007667169984548) (lf 122606218076311)) (node (lf 1564849) (lf 8043564129339985739806) (lf 1564849) (lf 1564849)) (node (lf 67626341195859) (lf 15570108449) (lf 67626341195859) (lf 67626341195859)) (node (lf 138005018534075) (lf 1062926485121433612) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1417261) (lf 9371657637358869921808) (lf 7748542345840383574084) (lf 1417261)) (node (lf 119310502109321) (lf 9372062974519473537064) (lf 119310502109321) (lf 119310502109321)) (node (lf 14967070935) (lf 945847192018108454) (lf 14967070935) (lf 14967070935)) (node (lf 3293455) (lf 7453376396575170412558) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 13020315786) (lf 3457297) (lf 10066624534) (lf 13020315786)) (node (lf 11879686285) (lf 9371864802941729341456) (lf 8560235113882099269700) (lf 11879686285)) (node (lf 7969930299079227113608) (lf 9371864818334892130348) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114587351) (lf 1157559255793827878) (lf 17114587351) (lf 17114587351))) (node (node (lf 113811198828687) (lf 3522875) (lf 135253218738246) (lf 113811198828687)) (node (lf 31339772796967) (lf 9297942723055982067736) (lf 31339772796967) (lf 31339772796967)) (node (lf 13893198023) (lf 9371864833728054919240) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314408012) (lf 1108019659557224564) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 972878685320454280) (lf 3342697) (lf 747682203089272858) (lf 972878685320454280)) (node (lf 1548349) (lf 9371657643955939688476) (lf 1548349) (lf 1548349)) (node (lf 1098999269653364932) (lf 1157554855733985288) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 909801896485994504) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 122608365592719) (lf 927848736091652124) (lf 1107994367903711268) (lf 122608365592719)) (node (lf 1548449) (lf 8043600158137004769310) (lf 1548449) (lf 1548449)) (node (lf 67626072694859) (lf 17248977012) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052310303523002) (lf 8707610877302113878028) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 110512261177481) (lf 3293467) (lf 111061009776666) (lf 110512261177481)) (node (lf 11745419407) (lf 9150287705672744402968) (lf 11745419407) (lf 11745419407)) (node (lf 981897982089117834) (lf 8043618184630142189620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 663585) (lf 1044942876494856260) (lf 663585) (lf 663585))) (node (node (lf 97316511015049) (lf 3408201) (lf 134156257230956) (lf 97316511015049)) (node (lf 135802505322647) (lf 9150404799263056248856) (lf 135802505322647) (lf 135802505322647)) (node (lf 5436416017) (lf 9372081008709192351820) (lf 5436416017) (lf 5436416017)) (node (lf 17047617742) (lf 78074452492296) (lf 17047617742) (lf 17047617742))) (node (node (lf 120407060603019) (lf 3309943) (lf 7453367395972985421850) (lf 120407060603019)) (node (lf 12685058205) (lf 9150404801462079504412) (lf 12685058205) (lf 12685058205)) (node (lf 119311441649815) (lf 1157516373094875148) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371822262) (lf 9224434961141814099976) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 3557105701) (lf 963877534721294388) (lf 1108015258624950308) (lf 3557105701)) (node (lf 5704851525) (lf 8043699237328807100446) (lf 5704851525) (lf 5704851525)) (node (lf 138003407855819) (lf 1157560354231730198) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 7453376395475658784780) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1663115) (lf 3227943) (lf 16778215460) (lf 1663115)) (node (lf 7583703057) (lf 9297870665461944008728) (lf 7583703057) (lf 7583703057)) (node (lf 130306960629963) (lf 9371900852629469298742) (lf 130306960629963) (lf 130306960629963)) (node (lf 9445732885817342951584) (lf 1044943976006484038) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 47832447049751) (lf 3490127) (lf 1062931982679572502) (lf 47832447049751)) (node (lf 8120639529) (lf 9298059816646293913624) (lf 8120639529) (lf 8120639529)) (node (lf 185823505580115) (lf 9298276025712291807322) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175145137) (lf 134149546344456) (lf 16175145137) (lf 16175145137))) (node (node (lf 10478164982626875817996) (lf 3391869) (lf 9076861018447473901594) (lf 10478164982626875817996)) (node (lf 12819325111) (lf 8043708243428550230044) (lf 12819325111) (lf 12819325111)) (node (lf 9076798001593970114710) (lf 141296774037518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 127552744914956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727112241161) (lf 1117009268907638868) (lf 891820483057057842) (lf 57727112241161)) (node (lf 118211393167559) (lf 9150395800859894513704) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389369941) (lf 141298384551972) (lf 8389369941) (lf 8389369941)) (node (lf 140204578693311) (lf 108861181181966) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 918828891648401546) (lf 3506479) (lf 15838576690) (lf 918828891648401546)) (node (lf 1482805) (lf 9371702677753190219800) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 8043708259921224646714) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 1157552661676752978) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 963857191877664914) (lf 3318163) (lf 8707745990788493377558) (lf 963857191877664914)) (node (lf 67624059232283) (lf 9372080980121890029592) (lf 67624059232283) (lf 67624059232283)) (node (lf 64327403610195) (lf 137449759055994) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675405039931916340) (lf 9224065665972369047560) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 34636696870927) (lf 981891930814890000) (lf 129749620244516) (lf 34636696870927)) (node (lf 499769) (lf 6862945487022662680606) (lf 499769) (lf 499769)) (node (lf 14564368585) (lf 2105394) (lf 14564368585) (lf 14564368585)) (node (lf 67627146502203) (lf 8559982881516640485388) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1044936279962468488) (lf 9371630615761105649680) (lf 1107996566926999602) (lf 1044936279962468488)) (node (lf 99135754527527676485861384) (lf 9371846801737359360040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1826911) (lf 129749620129825) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 78068681310222) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 303117) (lf 3227927) (lf 108861718052886) (lf 303117)) (node (lf 15906218125) (lf 9372080975723843518480) (lf 9224317900536851087428) (lf 15906218125)) (node (lf 50033081294923) (lf 9150548925446248644652) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114587295) (lf 141300398063666) (lf 17114587295) (lf 17114587295))) (node (node (lf 927837191354318991) (lf 3440961) (lf 129755928952906) (lf 927837191354318991)) (node (lf 30239992635415) (lf 7600869289869380583448) (lf 30239992635415) (lf 30239992635415)) (node (lf 13893197967) (lf 9372026963314640552008) (lf 13893197967) (lf 13893197967)) (node (lf 139104396091565) (lf 5239505895649074839560) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738724379) (lf 3408241) (lf 909811792090529818) (lf 50031738724379)) (node (lf 8389107771) (lf 6862963500321660567580) (lf 8389107771) (lf 8389107771)) (node (lf 48934106587159) (lf 1157562552315494408) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684415537855774774) (lf 1125974681821003784) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8191210140627843104910) (lf 1135014318951071772) (lf 1062960569982205988) (lf 8191210140627843104910)) (node (lf 2105529) (lf 7527109338470707314718) (lf 2105529) (lf 2105529)) (node (lf 104576584825608357357961242) (lf 17249026170) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 891789696731332620) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 109962438246537) (lf 3440925) (lf 135250265948186) (lf 109962438246537)) (node (lf 1433743) (lf 6420178589958019465240) (lf 1433743) (lf 1433743)) (node (lf 42336231399437) (lf 9150666023434607001652) (lf 42336231399437) (lf 42336231399437)) (node (lf 1827025) (lf 1098986069003108385) (lf 1827025) (lf 1827025))) (node (node (lf 7674566190327676371080) (lf 3539273) (lf 137455463252086) (lf 7674566190327676371080)) (node (lf 1107989974287310998) (lf 7600896311467144855576) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16174948559) (lf 9371927890719907987540) (lf 16174948559) (lf 16174948559)) (node (lf 17047339182) (lf 7453124191697502322696) (lf 17047339182) (lf 17047339182))) (node (node (lf 102815008776331) (lf 3424633) (lf 8707755000186771390490) (lf 102815008776331)) (node (lf 16980091037) (lf 7600896313666168111132) (lf 16980091037) (lf 16980091037)) (node (lf 135804116164807) (lf 891789696731193356) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 639588115316588556) (lf 2039929) (lf 2039929))) (node (node (lf 1324087980348211239) (lf 1144021519816441908) (lf 882796790993535014) (lf 1324087980348211239)) (node (lf 954875284611965122) (lf 9371900839435329765406) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9224371956933029675210) (lf 1157516374034399258) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872510601273245884) (lf 8560199054298754662412) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 42333143965709) (lf 3408169) (lf 111061815083046) (lf 42333143965709)) (node (lf 16174686383) (lf 6641584554839210524696) (lf 16174686383) (lf 16174686383)) (node (lf 114912724033677) (lf 9371909859828724056118) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 1157559257941311558) (lf 1908841) (lf 1908841))) (node (node (lf 1252047979033116695) (lf 3277139) (lf 7453232285785140805654) (lf 1252047979033116695)) (node (lf 12416639129) (lf 7896134288639582126104) (lf 12416639129) (lf 12416639129)) (node (lf 133605361361107) (lf 9372063014101892137072) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 675614713312362504) (lf 16846332147) (lf 16846332147))) (node (node (lf 103914386186381) (lf 3506557) (lf 891803990382395428) (lf 103914386186381)) (node (lf 12819292335) (lf 8855401011470265925660) (lf 12819292335) (lf 12819292335)) (node (lf 8120901719) (lf 1157559254183215118) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 137448349712396) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 89464347826477860678582280) (lf 1117024662070427760) (lf 1062957271447273522) (lf 89464347826477860678582280)) (node (lf 117661570228418) (lf 9150404808059149271080) (lf 117661570228418) (lf 117661570228418)) (node (lf 8389369885) (lf 107760797122596) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 129751902421006) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 25840603766799) (lf 3277107) (lf 111063828348996) (lf 25840603766799)) (node (lf 64325524299827) (lf 7895981166252251250712) (lf 64325524299827) (lf 64325524299827)) (node (lf 43435743043599) (lf 8855401027962940342330) (lf 43435743043599) (lf 43435743043599)) (node (lf 136355079848104) (lf 1126015366369067090) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1253401) (lf 3473761) (lf 7748524306153106620438) (lf 1253401)) (node (lf 67623924949019) (lf 6641539521041959993372) (lf 67623924949019) (lf 67623924949019)) (node (lf 12544200349672429731908) (lf 1157509775756574728) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104933028053) (lf 909801896485879816) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882882575) (lf 878297595049787416) (lf 891820483057057828) (lf 52228882882575)) (node (lf 466977) (lf 8855193846986918133790) (lf 466977) (lf 466977)) (node (lf 14564270233) (lf 13288128545) (lf 14564270233) (lf 14564270233)) (node (lf 13946297033705294348346) (lf 747674506507878412) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 11745468555) (lf 9371648630159615164432) (lf 1126029657402867762) (lf 11745468555)) (node (lf 110514274869385) (lf 8855401018067335692328) (lf 110514274869385) (lf 110514274869385)) (node (lf 6376087583) (lf 137449758998564) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 945833992576598030) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1677860873) (lf 3408153) (lf 129752439291926) (lf 1677860873)) (node (lf 1433647) (lf 6641530511643681980440) (lf 7748542346939895201862) (lf 1433647)) (node (lf 1486246156383649867) (lf 9372062976718496792620) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 778273) (lf 141302814277682) (lf 778273) (lf 778273))) (node (node (lf 26939175854089) (lf 3547567) (lf 127557442535506) (lf 26939175854089)) (node (lf 65424633159703) (lf 9371756720948718764056) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191291231262545068174) (lf 8855401037858544992332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554573168812) (lf 630578717038575624) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1270064576834289691) (lf 3506545) (lf 1125984577425539098) (lf 1270064576834289691)) (node (lf 4094009373) (lf 9371720694350722990108) (lf 4094009373) (lf 4094009373)) (node (lf 65426781003847) (lf 9396297740) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 9076680864566774104072) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270365) (lf 954870333990141982) (lf 1044950569250865188) (lf 270365)) (node (lf 9445588753034933305504) (lf 8043618172535514284062) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003542139083) (lf 1157533965952270358) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 7305793435686459179020) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10403029131) (lf 3408159) (lf 13153894436) (lf 10403029131)) (node (lf 12819226767) (lf 7379409281792660979736) (lf 12819226767) (lf 12819226767)) (node (lf 100344237589254090412032012) (lf 9150422830154240180278) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1810641) (lf 1157560357318737988) (lf 1810641) (lf 1810641))) (node (node (lf 10403111059) (lf 3260747) (lf 9076491721079005593622) (lf 10403111059)) (node (lf 1515577) (lf 9297996766251510611992) (lf 1515577) (lf 1515577)) (node (lf 14027432081) (lf 9150666042126304673878) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188991568) (lf 91268592222216) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 8043618172539944263826) (lf 3539321) (lf 9076707896060143026202) (lf 8043618172539944263826)) (node (lf 4228341791) (lf 8855274910680699322396) (lf 4228341791) (lf 4228341791)) (node (lf 122609976533143) (lf 1062926485121409036) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528305946681) (lf 84671790792716) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100617059377319) (lf 981891933633462330) (lf 8560172046994641551398) (lf 100617059377319)) (node (lf 116561924366530) (lf 9298140884738121613342) (lf 116561924366530) (lf 116561924366530)) (node (lf 9224362949183415074970) (lf 909815645750247450) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093889002893577470046) (lf 9076743917160580661260) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 112710479093899) (lf 3522857) (lf 134151559610406) (lf 112710479093899)) (node (lf 11879653521) (lf 7527028270378879615000) (lf 11879653521) (lf 11879653521)) (node (lf 130305886822541) (lf 9372026953419035902006) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500509225) (lf 1044946175029739594) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 100615985504407) (lf 3424597) (lf 891795194289471510) (lf 100615985504407)) (node (lf 16711622837) (lf 9371873814539030609944) (lf 16711622837) (lf 16711622837)) (node (lf 133605092909203) (lf 88520082333708) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 693629111821877256) (lf 16846315731) (lf 16846315731))) (node (node (lf 990879889489084556) (lf 3408255) (lf 1098969576328445988) (lf 990879889489084556)) (node (lf 17114325167) (lf 9298140883638609985564) (lf 17114325167) (lf 17114325167)) (node (lf 5973385241) (lf 10805788698) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 7231799293808627335180) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101716168335497) (lf 5756068777307456864272) (lf 909835981346619442) (lf 101716168335497)) (node (lf 40136939708425) (lf 8855274917277769089064) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832853149) (lf 111059332055076) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 675618012786769934) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1215997190170869775) (lf 3424565) (lf 134153572876356) (lf 1215997190170869775)) (node (lf 11363716799950966136868) (lf 6862972505321892069400) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12322848423588720623630) (lf 9298140900131284402234) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8255266891) (lf 1126027460996972648) (lf 8255266891) (lf 8255266891))) (node (node (lf 10330573028833030774792) (lf 3162467) (lf 8560199059796312801302) (lf 10330573028833030774792)) (node (lf 12685107355) (lf 7526983236581629083676) (lf 12685107355) (lf 12685107355)) (node (lf 121510330785989) (lf 882794046778015752) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863540) (lf 1125974681820889096) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86441664369572614550765582) (lf 918841536568459288) (lf 1062957271447273508) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 9371720695450234617886) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626206978123) (lf 14093533217) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067032763) (lf 909804095509135372) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11678351498) (lf 6862900443329807499280) (lf 8560181070686570725444) (lf 11678351498)) (node (lf 128107132035269) (lf 9298239969427482083368) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523604047) (lf 1157533967026012198) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1107963581577969678) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40133852274697) (lf 3522841) (lf 91269800181786) (lf 40133852274697)) (node (lf 11879702671) (lf 7526974227183351070744) (lf 9076843028238220197958) (lf 11879702671)) (node (lf 120410416439435) (lf 9371783754641110941742) (lf 120410416439435) (lf 120410416439435)) (node (lf 761889) (lf 891820489163980868) (lf 761889) (lf 761889))) (node (node (lf 82209907429036952849072140) (lf 3227975) (lf 137453047332946) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 7600878297068635340824) (lf 135802102669479) (lf 135802102669479)) (node (lf 5436448841) (lf 9150666036628746534988) (lf 5436448841) (lf 5436448841)) (node (lf 17114734799) (lf 8559919828922833928200) (lf 17114734799) (lf 17114734799))) (node (node (lf 120407194837147) (lf 3309941) (lf 1062934181702942746) (lf 120407194837147)) (node (lf 12685107373) (lf 6862999529118679597084) (lf 12685107373) (lf 12685107373)) (node (lf 65426780905495) (lf 1157509776025010188) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 9002920909869565952008) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1319069) (lf 981891932693938220) (lf 1126015363751493668) (lf 1319069)) (node (lf 1728707) (lf 9371783745845017919518) (lf 1728707) (lf 1728707)) (node (lf 138003676356819) (lf 1062938032812687382) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672121417788) (lf 8707745985290935238668) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1171595) (lf 3195173) (lf 15570108452) (lf 1171595)) (node (lf 7583703087) (lf 7895918115857467949080) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082829) (lf 9371846809433940754486) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105561) (lf 1157536168196784198) (lf 2105561) (lf 2105561))) (node (node (lf 1237015) (lf 3457357) (lf 891795194289356822) (lf 1237015)) (node (lf 3825639465) (lf 7896107267041817853976) (lf 3825639465) (lf 3825639465)) (node (lf 1728595) (lf 9372081014206750490710) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 111059801817096) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1286173) (lf 3277179) (lf 8707908122574102265882) (lf 1286173)) (node (lf 8523341879) (lf 8043681221830785957916) (lf 8523341879) (lf 8523341879)) (node (lf 8191327264458147414166) (lf 1125988426924900364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554793) (lf 107761535320076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1384489) (lf 1144026468625399884) (lf 7453376409769309945894) (lf 1384489)) (node (lf 1468220762757857351) (lf 9372062969021915398174) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6241869901) (lf 1062938033081122842) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002893308837950) (lf 9529753614) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 112711552868493) (lf 3506477) (lf 13288128562) (lf 112711552868493)) (node (lf 32439284441139) (lf 8043537104443686584344) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707800064226900869260) (lf 8043681238323460374586) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621361843598065704) (lf 1157559258209747018) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 118208171532435) (lf 3473751) (lf 1125982378402398230) (lf 118208171532435)) (node (lf 9150418326558640242840) (lf 9371927857734559154200) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8929206032956583854226) (lf 141301337702433) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 8559982879317617229832) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 3539327) (lf 108856349179940) (lf 1302559)) (node (lf 516153) (lf 9372062967922403770396) (lf 516153) (lf 516153)) (node (lf 14564384981) (lf 2105380) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 693631311784656908) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 128105521160329) (lf 6641512492847125954576) (lf 1107994367903711282) (lf 128105521160329)) (node (lf 57729259970569) (lf 7822320299542938452008) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980353229) (lf 115457378631716) (lf 16980353229) (lf 16980353229)) (node (lf 2105593) (lf 693632411296284686) (lf 2105593) (lf 2105593)))) (node (node (node (lf 96216999387275) (lf 3522871) (lf 115462009143366) (lf 96216999387275)) (node (lf 16376070325) (lf 7822203197156533583896) (lf 16376070325) (lf 16376070325)) (node (lf 114912858300559) (lf 9372026955618059157562) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 1108015261510713452) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 828750302635278472) (lf 3309923) (lf 9076743922658138800150) (lf 828750302635278472)) (node (lf 16845889723) (lf 8043492070646436053020) (lf 16845889723) (lf 16845889723)) (node (lf 9003002018649834406084) (lf 945844441561317384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 105014032031887) (lf 1135014318682636312) (lf 909835981346619428) (lf 105014032031887)) (node (lf 1564833) (lf 6862999530218191224862) (lf 1564833) (lf 1564833)) (node (lf 52232909905947) (lf 17248878696) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144052860663513306) (lf 1098955282677268492) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 59926403915789) (lf 8855193839290336739344) (lf 8560199085085080240196) (lf 59926403915789)) (node (lf 128106595131529) (lf 9371765739143089799212) (lf 128106595131529) (lf 128106595131529)) (node (lf 14967070927) (lf 1157540564095877158) (lf 14967070927) (lf 14967070927)) (node (lf 3326223) (lf 8560235084195285319694) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p35927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58408480bf0036005c00c80970336024c036800900160054975800100c601946f782b706f60e0c1c792ed25f628ac16982cd146228cc18992f725c607b41078a2f06764b3430e8a4704ee1b6c96e52f786264bda6f7c093027e00040318ad11bde0df41bf80ff1456078411281bd26070d1c0fd4def800a0424103820b1bde193436b80bc9bdf37bc6f88396a603068496c863f072d21de0a68277105e24c443b52eb82c2042405f801b002e0064036800b002a4bac1bd92ed25f625ac51582cd146640d4823829325ff411497ec6d30c994bee1c692f985b24b9a975c03915a24bbc4b5800695a30424036819d03120424975810f15a12d96192827a96c70c3415b82d505b20b3c5b18b6525ef097c19992f58c3a09ca979c32525e309441cb52ef834203fa568c37f00da062c1aa862d0c06183496c8a8300e62b42976c19d03114bae1bf806d03160d2c1aa862d0c1a4b64974caaf00e629da973cb6925cb15bc08052e396ce0b6451a52e188de0f0296fc83306ee1fd444952dd8bbe1eba5f2ca65020a2f9296dc7c50d512dee5bd8105145d19f6264867d101904160d0856f02094b660d08104a5af06741a58188a5ab0e6432649418f162502969c6750fd14b463f188cc9283045c3b7882711ce2502967d2cb113d302e28c8c0b07854b3618d92c0908f211c965c9230ff54b261ce84268a2b14542878628a58f1f0439652c592aa220221bc40f086d0f261cd83c88f7f1f4c2fb87bea5871f4c3df52c18faa173c1bb814d111a4afe4a4882ca57b1f6435e882586ee244c48a88908fd3045c41287e9116e106a95dc8cd2573248c49e52b787320fb41e448db92aa236a461c9551185242649c8908a56b49f40d852b391f2192230ec87510ee1fbc3f8888d105e0ddc30e814ca5632124408c90d10212f6631c8631072a0e0409685b3017206325ebc58b1a511d9e32183950726017c058475b8fba1f6c3ad875d0ec61d9c6654bd38fc21f7c5ec8bd30ca22f5a938c6d524e11d6e3ee87db256231e43ad8c84a5631d843aa8c769a8f351c1e052af91ce228a955c46724894a9e0af8116a5471f843ef92a2a4ef490c1e047ed8fda2132934c84d078a499e3f688a480f706ac3f087df0fba1f6c31c863100f61b4c3bf878124e21a9c39287270ae60b842d884670a160a14243926704ca49ec4358e430fca22741e252679c2a32b470848cf8a6203b203dc7e10fb601ec35348b5838637aa436c46f119d1fae93481b480f701ec0d58381071e0ab43f087dd0fb6119c3f587830efe0b8432586cf0dae1aa410b81ed0d2e49dc9338e6d1b8639447408e89090e39842c48675083622d43f3886d2555499e148926724bd49de6b992af0522497c93b92a6a55f18fc31c8e891cea4abc1e083d107aa4a0471b52af913a1f9443592aba4ae37aa6b9c7e10fbe19a433583d1037e0f040d88d479146239c42547eb88ce01ec3f087df0ae6351c1ce85a7090e10746b987eb1cda4aac3f2889d07820f4495686691ce94ab61e883d5076638da955c7df0fba232c26384e3076e38dc2768e8925531b3c37a47eb8fc21f6c14886a9042e06d442587eb11460f1428b8d7aa54f1f843ef8845113a06cc1e283c1037e145c1e88c530ce2399a6a3c6390c624a842d84c538fc21f7c32a865718a501ee3ee87db0c7218c470e807b0d9e1dfc94f8d470b624a961cf864c9a8f119c2b985a7090e351c70a52a38caa195c65b407b80f63854950c39f253b1b5c326407b9c3a1f743ed929f253a1dfc325807aa53b12fc31c86310ae64a742d8529f8fc21f6c353529d88ce121c6a3ce111a53145c656c3c518171324588c89d0cfb24ec465407b8fc21f743ed87830d4e1aa4233821703da07c411786971a8e386433e807b253a384c467c67524891f8e49188b480f736c423384bf1c3a18fc31c8631072a0e242128445090e056c6948e110a7a145c1e2889d113e1f943f388cb0ff6132403e807b021a012c588467d9c361f6c3f086a7097e387431f86390c6213fc70784ed0fc6192433a8e13090e384429e8517195a19f460547e391ee23f43f187e91132233c26384c5253a142c28b8047084a384421483ab07a20f3294ece130b1236c294dc503188d4a66276928690831fb44205297873a11141db529584ce4a32949c50b09914a46148851724f54a3e36f86dd251b098c945d279098d4a2647388d0a50b4a1432452878c92131c942c8fd2507243446752818a060ed293fc3ed0cd149f63248845127623e293dc4c904ca49e646888e710e149de49d886aa4eb070c0d952738522494e324925304c949c63ef87db071e0e0439287270a660aaa937c4d1000d49b62199246a4d71b8c62c5269908a1f944358264a4cf06d4932d22910d5498e43587e5108a06ca930c28f1b4d497e1488264a4bb23f4324483d927220f292dd25724b3494c324525784e2098a92ac675248d48ae91588b4a4a723f4928c90d10dd493e2149246a48b491420d524d91ce22e2925cdd1038638a2924c42d0831491e20c9245a46222d2921d2331165490649c8898a47f1f7c3ed852f0e4948f601a80a5011948ee14b81b2a47300d400352378c920f1491ac8f9246724ec44e52318fce48be47d8648a45b1f9442281b4a457248c47d522992762112913c7e10fb608a43544c2f8fc21f7c32b8655185d) (ReplayFast.packedGroup 6 0x17742f0815107623cfa9a5c72b20890bc650b835906aa0d441a5838106621f940ce81130036005c00c8097033600249798a551426299c5298a51149a1f4c1868073028a2964415882d0c1a12b43fc87ef110222341bb82bd0512298c178856d0eca1d643238a5f0baa2992979ca1706f209e497953458d9a1c9a9a1c66703d54cfe569807315094bce50b835906aa0d441a5837d0fca006c00b80970336002c979933ba6862b2299bc3eb092d4c4e1ce841d00ca0edc79f52f78736001a979c01525e6199435452f3837a07a250cc2b925ed285e3f2819d017e006c00b8019012e01b4004800b002a4bb40c8862d0c5e18c4304860d0c1e285c08c811b023a2864974c32704f1286650c896d000d286697487d3152a286456452e983364ba4989934126794ba60cd8a1925e6092c98492e904e64c2c1578725260f192c00352f3872e053c79c4a198cce28642044a17817e01b40ce81910c1e182430186310c56179c3f28113002e006404c819b001a002450b92f31426299c52f8a5d0fa6170c260814714b620ac41687f90fde238c47586290a2a153c2c78a630ea61d943ab86f314a6299418e87aaa5e7002c00480bf142e01b4976819d032218c4979809325e32adc79c52df83364c3497d930b028a0cfc14492de956f00dc0314ab58da61c9250cc39b267d285e05f806d033a064430786090c06179c3f281130036005c00c80970132066c0068009001600549a28a95142e293c5098a6314be2974189934a942f005c3f280bf00da06740c8860f002a002c004800d0132025c00c801b02264d1454a86090c0618c42f392ed0336024c99b933b0002286450b4a958fa61f5c5724a19817e4d040fd4a1795264bc41838a17065a2a541398aab154e28645548339260d2a5650d8ab515322ae455b82c3067e4b02549c00125f1285e5498a1715222a549a5c5c3028a153c40653498fee23d299dc00b0012024c03680bf25da06740c88631266e180c99d5345817e01b40ce81910c1e182430186310c56179c0cd9345149e284c5338a5f14ba0c4c0a287d30b8620ac41684c10ff21fbc52d88e311d614542c787530eca1d5c5298a6506464d1e37787aaa68b01b40ce81910c1e183430486030c6218bc31692ed0336024c99b933b000a4cfc9898ac926824d0e3e9933ca68306dc155533f8cce0f3c204533d95362a341398aaca67704ec99cc0371e714cde0ce812f25f2094418f8396a5f3018c79c47e5833a02fc03680150fca0dec0c8862d0201348e3f8892e9043051c406c629105a252447547e5833a03fa260c5bd0981187696f81448313252442c4113817e006c00b8019012e02640cd806d001a002c08481610c3a06241bd8383071a4bb46918a1114560b4c16682db146228cc52287d704e6044c41087e5101a032c0ac92dd8b76175c2ee8a41147a13062f484c084e70ccc1394d23871a02fc00a92f8852b1f5c13b88750fde22344968377052a1ce20c4c61d02c2042400b800d0016005496e8189142225ac0cf8d2306f205642ee85e1266b0edc81b44ef833e1784030815a8983152c260862909de4cce475933192922352478c7f511e218a2995c349265628d2997c62911d21fe44a992c2a6570cc41a783571466292498dc7d304e5348e0b08017002a002c004800d0132025c00c81090c3a4b740c48a11033e28ac4b5931b064e05642ee85e10bc6348c51c8a47145a0c6499253298c5a125a691c32704a2348c03083b71b994c6e00a800b001200340cd8099012e006400b801b0212058430e92dd031228dc5158a1114624c6c9958307070a0cac1978a2d148e4c9451c932d147a1b8c0f5932920854cb61d69036a657067c0ac83970bc2178c1288a39148e28b418a9324a653199c37e53278a9215842b68567147e291451e82c30dc2171c5b153258b961a14102843b10be230647988c0a6470ddc961932191164c7e4aa8952a63b10742d8531b80161f443ed87dd0fbe29245238a45062a1b7c161827710ea1fbc446837706720cfc08980c910424c6649d880ca62f1f443ed87dd0fbe29245238a4506864c5618a82c3259b1b7c9664189802a005c084861d25ba02fc036819d0312062c1aa83790c5618340ac92faa62729e40398abaa6231c0c3838ada9bdf467c2c4919484e70c2415c825f06ee37bc139530f929221d2986ca8900e62b5a985ca7500e62a7a984ca7300e62a3a97dca1500e62882966c27706ee37be43a894911192d8e3eb84f311aa1fbc475892d0c52147439c461d82c2042405f80170032025c0cd806d0012002c6f787530c3a0adc1bd838325da2d8c51582d3059a28c451992f7060a4b8a5b1c38306f60b645b1830516cd1876004800b0c3a3ce2568c117119a208e49188228c3b005400b80bf15a205846f792dd25f60de413c8015001600240cd8097002e0064515801b146e0e041be837906621d4c518831303d6199c52282c3259a187413b8a470db61b843d585db14794c1e16192c0a5f7005400b8ad1027e4bea6e6cdd11b9a0e5a97dc017003228ac3a98093001a002c81b92fb041600e403152fb9aba357c1cb825104b201ac5168a4308aa115c82087ad25f54c1625f80bca5f71a045234def801600246f78f3881ff02fc07f52eb8cce1d42692ca470dbe2912691c251064a34946918396a5bb02fc9774def827e)) (q (ReplayFast.packedGroup 6 0x191a2f3c2c30fae179c2ff860b14822924380834310422c2c51a8a1786121d9450b4b0b833e0c841a3839690430d0c16187d704a228b430ec31126450cee256819f0c0a0f1c32384070bba0cc62f083b681ff067c07f42f1869e4d0216ac2f10b61041608d81130036005c00c80970336002408282b70676187452a8b6916160b5416e816d178a0cc45f1461d856e0b4c16c82db151a28dc50e882115890cee08282b70236044c00b8019012e066c004801506762f7c5158a1300de05b40388a4d14b234b430e830d062e294c0f68a4a9a5b1f4c3528a6697bf0e3453ac0bf25c90cee08282b70236044c00b8097001a002400582d3059a0b6416d901d06763ce416c82cd05a60e3c1c6819b012601b455b81ed206e04dc99c807125f64cea19dc19b0b1e29d4037833b142228c41988a4494eb28bc50a8a73150a20860b6833186261f5c30e414580e601c451741058236044c05f801b002e006404c819b00120054198810514aa2da458592d902de15242b5857117be2f8c2e487d710410416198811b022602fc00b8019012e066c0498009001600540828a2b00de05b40b78071149a051479c4a1986920e5a0a2c00b002a02fc0828a2b14b24074256896d006e01940a28a4f14320dfc1c08349069e04dc52885ff0ba6031c323856114b9286655b8325049200dc03292f9261a04dc09985d3083a02ec13e85af10571b3c3264145942600240058313028a20ac3fc895314ea0d241a78a531432294253acab7049200dc0328a591426002400592f9026e294c09985ff0ba6107450c80bb14a216bc35186a5055e1d4c5308a670dfe1f643dd4515875a101a198c11b017e006c00b80970336024c004800b0a2a29d41988a3700de29e479c800b156e34b49888a949a5b2874004800b02724cdc9a08a8d155a286454d4331866234b4988c37904f14bc62ff86469a5b0cc40058009012629d409c92f09a2f345c53e413984a234b209bc139000204da97dc399095a17fc98487e50c8e10742b383b69a5b0c9497d46cb8fc212e43654d2b9a5634b41cb530d8c6218cc1cb530b8da60aba549c3ad0bb21172198ca750a2a046c00b80970336024c036800d0012002c00a8331000200145498251261a4c2c1bf838106920d3c09c933900e24cec25685ff1572019479f83b726124c8255cc5ff095a0e041bf85d3083a191c24b83f115714c2e986800b00120034049851514ea0cc45498251000a000408d80bf002e025c0cd806d26824c2c68c8f3f1a2a0e5c18f813926724c24038933b095a4c42985c251002e025c0cd809300da0034004800b002a0194259933702724ce4038930b267728845478aaf14322a7a99cca11146628d450c8a30a66f094497c53138fc21b2a986c0150016002400680930a2a29d41988a93000a000408d80bf0036005c0368d1714fa12b4986837f07024ce479f933726254c462ff9310a67301b404980bf023629d428a83310002001405d80150016002454980170036345c53e930d07020dfc2568065267204e42ff85d3083a1f942d787c50d521a4422d533981260cc4000806d017e046c53a8515000a005400580091526005c00d8d1714fa0bf4986c4ad04a20034004930d1a323cfc68a8397063e4c4e09c85ff26124c4698987e4a61b12b4128800d0016005403292f902724c2e2ff841d092e07ac1f69036a5f3002c9884d1780e601c45bd43318a2a29d408d8113002e025c00680090016005497c833106924ce4099433187020dfc036930d000600dc0228d171e7e0cc499b930b026d4cde1a38f3d0b1e0a3c0de8f3aa61b0e041bf809300da04d4099834d261a12b497b85ff092e1664989d3132643159c323530d86621f4c98652f994ea046c004800b25f14c4618f92faa5f34ce497c530b8bfe1f94984c5d10ba60eda97cc09302664be418f825125f7357c6ae8396a5eb12cc97b85ff25e7107424b4a9586ae0d241a7933a94fb28ec0378a7c86630cc40cd92fb26122a5418981450ada20b499f87ef05864b7e4468376957308cc0f44a97818e2a7a54ac38106fa0cc40cd92fb26120c4c0a2882d0fde22341bb82b905864c2c99f86670e9e0a940f44a758226002c80e47e5895a4cdc323458f946601bc53a4515817e005497742f189b6137436b85b4828f0e641da411b822602fc00d80170032025c04c819b00da0034004800b002a06743f282f1056e0dec97681910bce180c304860f028e047408c811b0a2a29545338a5f14ba294c3e983390eca163c16882cb14c6293c3808309142f1eec471d32106ed163e53387d314ba130452d87650672294438382730f76293c4a982d70ff2298c395907911d2153c1d686290b7e295a28ac19b05a60b3499d80070c5e18b41cc839b080d051e05f806d033a0dec0c8860f0c12180c31585e7071e0e0c0cd8a171426299c52f8a5d0fa6170c260814714b620ac41687f90fde238c47586290a2a153c2c78a630ea61d5c9a38a64942f02fc036819d06f60644307860d0c12180c97682b70336024c16982cd05b62a5450b82cd05b61cac54a82d325be04ac54b904526222a8c3808aa6952f2a5c55c827315554b7e99c813b03da4be250bc19b261a4bec984930b06260cfc96f92f485e31f940ce80bf002e00640368a1706aa0bc4979896d149a01cc52c860d0316046408d80068763) (ReplayFast.packedGroup 6 0x1b841398295155e0c440f68a6c8677067c28580c714f62a7c5458aa70aaa1b845b184ad0fae16ec2e28a69153a17fc20e87e508ba1a9402b872b15564bd43808123222904e616d82cd05a60e0c05f856706760ec453b897b15462a4456d87d704e604e455843b185b60b34169838312f22a3c54f8ad30fae09cc09c8aae8677159c2ee82db059a0b4c1c78383033e031c54f897315162a9c25685e70c8e2a943058aab0e02254c09c8a9885730b6c16682d3056e066c5188a33148a1f5c13992e3057228f42aa86e1052a0c440f68a2c857325ac0a2c383027317740cf815902430494090800682530b3409381450b1e29f4094806f018e29e44b78a810ac22082094c127028a29f4166858f05b60b4c1c78383056e066c51b8a31148a1f5c13992e3027228f42aa86e1052a0c4451682b90ac228fc2608b631482171409484ee857312b44b5833b0bce28fc2608a408273051453e84ad12d60b342c782db071e067c2ee85670c8e0cec3058a3f14921c1c5b44127833e02fc16c82cf0272049c5e480c717c21594080413985b2067c05f92e6824f067c53a40ff820a046c089801b002e006404b80990336024c00680090016005409c80ff14562954037816d00e2293452c82b91abe0c9c4b6819f1a5a0ec452d83310c5a18d42b08a5d018e13045288a5f069e18741cb8249024e067c16a815b083e107403343b1864e12b40cf85dd0ace191c0ac815d0c0a00dc52e80c714a20d3c1cb8249265a019a15cc0bf149e0ae43e887dd0fbe2f9498a8a628573293c52a819f017e34b415c8a5b066215242b0856d14ba298c06382c30dc229445b1834f0b8e2994197839704460aaa198ca5b095a25b42f3833114be130452e42b994aa159c15c4331895a067c30283c70c8e0cc420342b994aa12b40cf80bf0bba191c3028a5d018e29441a782b9072e09242ee819f203a4cb40ae803700cd0ae652a830706560cbc5258be5264a4cb452b4139820a067c08d8113017e006c00b80970132066c049800d0012002c00a80ff057225d451b806f02da05bc0388a791576092c53f832702720e5c1d8835706920d3c2a4863515922ab454d80c7157e157c2b18abd158a1c0c50b8ac10c3a29ac093c127000d29ae31a8327076b067c0ac41398fc22b0c3ee8ac7070234646ac8d6d027200dc53580670d02115c6c143b1864e092c4ba819f072e0d5c1a4834f15922ab454d80c7157e18141d88ac50e060ed455e8555142e2b0454285e6876b067c2ee864709560ecc81b43b1833e25d454183b50762191c542c4ab26690ed61da902295070c9c379827c94ff092c0cf8a8d152a29fc1cb87d10fba1f7c5639315158929fe190832f158e1f54178933c8573041497482b894f72a840638ad894d3031c55084c115492866314933309e5285e3e985bd0eca21d631487bb263e23a230ec327033e048c0ac45e7833e2a0a15cc0150016003404c8097002e006c08d810501fe044c05f819b00da179c0b6816f00e2187450b85490c7e15842b6856714d229ec178824b033e21d45518adb15b20ae43eb86e104e60a545588307143121d6125819f018e2a9c55087d7058621d437084c1072e2d8c55285c515722a7253dc0bf159e0bc454b4a69817e29ea50bc24b017e29fc53484ad142e29dc1788a8494ef18141e38a77150f0e7c29f4a85833e2a145518adb0fae09cc558832106920e5c3ed872b15ba1c0c6c54a85818e2a9c43a8a850fb62aac39587011b152a160cf839706ae0d245558a990e02254c5528a838bae4bc243ac2c30fae0c1c19783771552223436f87ef10ea09da534c24b033e0bc454f82b915064d0c56987d704e62abc19083970fba29a456a4a8386ae0d2456b931b155d29fe05f8971151e29dc53dca91018e0bc45454a778c0a0f1c29f854514e71b543264a1784964d0a30ec06f033e02fc0cd806d1a2e29cc256861d0a9218b431a863f0ac215b42b38a81150a29fc3eb82c30dc213045b18a830b8a29ec3f3c41d0fca117402b92f50246442a30ec4ad00de25bc0b7816d03361f9c54287d70586208454080c70b1e285c30e87dd150e29a618a92cc8c3b067c30e8646942f175c2ee8a83098229fa30ec2c30fae17fc3058a8315121c044a98a771616094430e8a6892a70b0c3eb8a1690430cec407c7db0fc21aa23f3c4ad00de25bc0b7816d033e066c03687df0cce4bac19d874f08161b6c54086ff018e4bec2c78a830e322a243e984c114fe1bbc4a98a868bcf0054005800d0132025c00b801b0236041407f80bf033628c42f3821704964cac9a08a330fce4d0c52247e7820a067c08d8017012e066c00587d7058609cc4108a3500fa0c843fd83970fce1f744078a4701960c5436f854f0529208616187d7033e09cc51a8321072e1f6c3ee8a49148e0cfc381831511c61efa2f3ca31033e02fc0cd806d1a2e2dec2f385490c6a15842b68567264e28fc5228a3d148e1f5c16186e109820cbc5b18a4102b21714091812725ea28e22f3ca31262e12b44b5819f067628fc4108bc5148a1f5c2f34bc5895a199c975840b0e9e1b6c37f871925f6292452087d30bda0d0c2608a3d0dde291c4a9c3150b821d5c3dd879d12a625544a2482192d60cec51f8a33104229143eb870525ba2da6256819f0c8e182c9a548218cce06f40f344ef89de28e22f3c5e725ba))) (q (q (ReplayFast.packedGroup 6 0xf9c4998859922a22aa42bc8a912622442410c3e7074214222f3c7f710ad09162f387df0fc20914334461d871e0e2413c45e78fb61f8462b87df18b6091461f858f8ca235fa122c7db0fc2315c3ee8c5d048a310c33f858f1b05091612280150fc21f7c321863f0bce18741d6866b081518763ed87e118ae179c5e88245002a1f7462e863f072a0e3c30e868111322ffa30ec7dd0fb631743ef8c5b188e1b743f08c570bce2f44329858f1ce6187473e45e78b1e179c6c146b9816e001a30ec2450b1e1f6c3ef87dd0c7e18c437a86cd0da23a04734800d1c5a0fb4726853d0a2e313a2f3c245002a163c3ed87e118ae1f7462e86430c7e18e43408a4b17fe187450185e708ca102c02480610c9e2ca442c8c47104228cc35c4821848a00543ed87df18b618fc1ca838f0aba208235cc7dd0fb6317418d85cf0fc2315c254824703361f7c62d87d1072a1ae242cc7dd0fb6317418d85cf0fc2315c254824703361f7c62d87d1072a1b742aa86b98e7a24b449787ef0fe220b440288ed0296027c314810902d201b400d8b8a8bcf1f6c3ee8c5d14961f7c62d87d107420eb462386dd0aaa171c2f3864f0e7a24b43f788d509e5179e122801507260e3c0f542458fb61f7c62d87e118ae0e4c1c785e70c9e194c5e881eb0fb61f8462b87df18b6179c3298bd10fba31743e882450052009c5558a03033212a435c8c430cfe216402480a310121fd448b86ba90b31f6c3f08c570fba317433f858f1a72013c51e46b98fb61f8462b87df18b6179c3298bd1004e280c0148aab147e091435c8859136a2ffc0268a3d89822ca24dac58f07260e2410a48598fba1f6c62e858f0fc2315c1c983891a721a0410a8bfe8d731f6c3f08c5709521f7c62d855d03321f7462e80490146200c40288070fde1fc43f9882d10b2206444888ef01ea1ae4594806117fe1a0418c82028d7302fc3ee87db18ba1f4431883950702173c18d862902960ddc0b88109031a2e2a2f3c58f0fb61f8462b87dd18ba190c31c86b90d0219fc5ff8c43149628f44da84650092017c0308a031652066c12385cf0636179c40187ef105a0532525c7db0fbe316c31f8395071e0b2451f882080b301640034a3d8fb61f7c62d8c470aaa1f7462e86dd0fc2315c35c867f18861a045ff858f0fa20e4c1c4873d125e1fc44028a4b0c3a280c1238a3c94971f6c3ef8c5b188e15543ee8c5d0dba1f4439e892f0fe220143f08c570d7219fc621868117fe163c1c98389048a28f610a85e78092017c501819b0bcd1ae62c787db0fbe316c3f08c570fba31743e88d07048a1ae448887f1125e28fc51e8c470dba155439e4a3d8fb61f7c62d858f1a0e28fc73983ff0fc2315c12286b912221fc44288e2d147a1574555802917a2004c0e84a3f858e0b245e88029155528f62c78d071ce60ffc3ed87e118ae091435c89110fe224bc3ef8c5b0fa218fc31c873d14671b6c28446b98fb61f8462b87d10d710916122824717a2009c5014a178c7e0e541c78106936b163c3ed87e118ae1f7462e83ad188619fc68383ff1ce525ee12385e78952028a2c7c7db0fbe316c3f087dd0c7e18e434a85e70b1e15542ac8c47187e0eb428049758b1a39524b9c24709521afa4b7c3150f41163e2f387e10fba1a5434b87db0c720e541c489730b1e2ca4030815c8b1f163c33c87db0fbe316c3f08c570fba31743e8863f072a0e3c2e7831b0f4225bc4a3836d058e0b243f78bd11556243c08386bf0052129461f49738fb61f7c62d87dd18ba18fc31c86db0dba4a6a4b7c31b0b9e1cf43d0896d925a254e4a4894691331874501801d1043041c555461d8c860e541c9805f0169179e3f087dd0d2e1f6c3ef8c5b18ba26d41c7881f16ca179a2c7c7db136a163c30e881f8da2193230ec7dd0fc20e3c34b8b650c39163e2c7838f07120a0c30e47e78fee207a30ec7db0fbe316c3ee8c5d0bcf30942ddc6df1b0d163e2dd863f0c7214043ef87dd071e0e242c745bb8fc21f7434a87db18ae1f7c62d8651187e0e3c1c483ad0b1f09e437e4515a57e24b2277c649113224e447b44c18c720e541c4815c883f010c003441d8176001a1d8c389070201ec18243118dae0c4219dc1c317f10cc693e81b486231f743ed877f0b5601ea15cc84d24ce0f0a15bc28f0fd50a56298811284e702ec01e8006828b1f843ee869482731f6c3058646825f0d2c097818e8253198c3a84127824e0c3c1858b14824f2c3c18c8b3a8237348c447411387360f3a082c4b30a2903fe406814c813312b400392f70732101a00dc3810c62063a00cc01b002e006404b8099033601b4006800b002a044c08d8105033e03fc15b838f024e04a45158a5500de05b40b78071149a296469684ad0272296c19885490c5a18d42b0856d14ba298c06384c114a2297c1658a4f0dc22d8c2e287e714ad04e6256896d071e067c2ee85670c8e179c305860514be299c52e80c714a20b441658a63149e1c044a9814514a504a609382b7033601b416982cd05b604a415c816d02de01c409c897515362a3456287d7267a04841888abd0aaa1b8414a8315158e178c13943118bba09ce1c183b482730b6c16682d3071e0adc05f8139067609cc1d88a7b15462a4456d85550dc20a541888a6f061207b455843b18ac229da139c2db059a0b4c15b8a8f153e2b4c56687d70aaa) (ReplayFast.packedGroup 6 0x1f6c3f081cb177a21fc571819913a618e41ca838902b2042401b8121154e001c63f894502460cdc3fc8cc5106a17bc0b94aa78fba1f6c3f08cd10fbe333c30e8c310dbe0c544e987d1006e04840038c7f024633142e0875f0f390ace3ee87db0fc21f7c30e81cb177a21fc571838f070202fc06180c11976091415787210dee0aca552c1990b9e2992551cdbd0e62370a429c91510a529de0cc8a7695431f7c3ed9344952b1f7c3ee84f9151f1b4437a4a7f816e29a601b800681c3038400347f586ee03d4447833b926220620e5c7f50fc21f6c4e9838f07020cec0e582af0a2b037400341cb8fea1f6c3f089d3000e1f6c3f083810c620e5419d81cb0552063408486ff0fbe333c43f8ae3059215740cc80490fba33443e8887916ba0acc2e7831b0db6052c28a873886771f6c3ef833b0e4e1b34159433b848a1fd43ed87e113a60cec0034a5996ba173c5328a3f01e52356447837686771f6c3ef87e1199e18fc318839507020cec3828cbb01be150405d818c8feb0e5401a8a5886771f6c3f0887f15c618fc318833b016e02ec6d385410fe90cee318839507020cec0c648798c720e541c4811902b10cee05f81cb03561f6c3ef87e1199e21fc57182c90aba1f7466887d10c720e541c483810566056436d8b5d0e72173c18d892b125a1fe43f78879128e0a6c3ce83330ea607861828c7e83971f843ed89d30fbe333c0f08039000e02dc0e58bbd01ba037c1228cbb0e561c146e18e091c3a01ec1d88e8d05de31fa0e5c7dd0fb61f84668838903c2274c01c8007016e18e41ca815916ba0c6c43f8ae305661b6c05f87df199e0b242ae81990fa20e4c1c7838106761fbc40b888d125a03d439e8739002a193c37f81e9055a2fe412281cb14fd0cee3ee87db0fc233441c481e113a600e400380b70c720e540ac8b5d0636173c43f8ae305661b6c05c819900921f44318882d128e052c3ce810d0ea616cc66242b38fba1f6c3f08cd10fbe333c1c7838904fa0cea0f0c7db0fc221fc57189d3071e0e240f08039000e235413e87e10fbe1f743ed863f0c620e3c1c082b305561bd412280c519761334534854091ab1f843ef87dd0fb630c454787dd0fb61f8466887df199e1b7c46a4a8f8dee0ace3f087db0c7e18c41c783810d9a1b441598541151d1fd60628cba867716ec61841e18fb61f7c3f08ccf10fe2b8c164855d03321f7466887d1071e0e240f0801501ea20743fa89350676193c54a873c86771f6c3f08d9307260e3c6ce81e30676364208dc11b06ed07866768d930fc21f6c1c9838f03c236440e08bf8953f1f843ef8668953b066407b80a3153720644988804951f32ec062824490ff2a3454d80d1817e1f843ed87dd19a21f7c66787d101a22a3c06a80d3017202dc5de8b5d19760914395854f0e0a0af419e8dc31cda3874086810b251e31fc39c83b1126e0a6c3fb887e95371f843ed89d3153300e40034a9792aa21e254ac6db15231b7c13e8c30951f18e41ca8389151a02dc0ac4a8d872a0e3c31f8102901b20340a54a8b85921ce407b8a89926a2a16479881c950708fc35f4a818082001a53fc33d06ed299618d814c92df1b7c4b748d59c36381c1c783811b4a0aac46a4a5f8fc21f6c52f865114c9297e3f087db14be323a53eca7911d129ee3148807903224c447647f38fe6201a53cc955106929de07b8a3f029929d6435892192762482537c2ef24a529b6262927904c129ae6d08e19071e0e041578e8105260912534c7df0fb61c9a52cc0370035280e1c98389042a280c03249bf8fc21f743ed89bf14b23342533c0b51419299632b8bf894c738dc2168e6094bf194c5f34a5d95ca1c1456e4a5b8fbe1f743ed8cd30e0a32fa52cc683183126fe3f087db137d292e70e92611c1126fe33f868518290bd617a87e10fbe19ac0a287db0fc232843ee8ca714961a046038a03137e001c52d82f514b21b6c0a287db0fc232843ee8ca714961a046038a0307120e4c32789bf0fbe32943e8863f0c620e541c782790dee294c36686cf0da20ecc1f683ff0a7a07840838c991596153c0cc873d126a1fd440e8a5d048a03140794a5d871e0e241c082af036e02dc18281fa94b71f6c3ef8ca5071e0e241618279185529663ed87dd194e1f7c652838f071209ec2dd8c2a949705146c14a0787fe0eca46ac28f048922063fb880a85eb1f7c3ed8ca50fc2328417a8bed0ca635fa17ac7df0fb632943f08ca111aa0e4c1c781eb05ea163c64342f5828a0e241c9821514061f6c4df80070092005452587df194a1f7465387e119421f4431c8395071e0e040138029140e0194565819b048e12a4051855d0592200440287f90fe2220440c892f01ea1ce405f86ff02b20424090812304f20abc6328c9d18560914187825f0ebe0bd246ac1450fb61f7c65287dd194e1f846508393071e301c3408e730ca2194c6438bed03d6009c50388d5168a130452bc03900cd0ef61de8a55a46a1922529c7df0fba18fc31c86f70dfa1b442804877832e21da528c277261e205a527c643072a0e4c01380b491ef23dc3244a4d8c9248ac20b4a4b8fbe1f6c65287dd194e0e3c1c486db0dbe0a0c6154a3f905a252440b49138fe6244a51ec38f071228ce36d828294070e4c1c489b58072085246ac13f03fa1a04026806b1a7122ae3f087df0cd600a433448998e7a)) (q (ReplayFast.packedGroup 6 0x1daa41bc2af106e3172416c7dd0fb61f7c669863f0c620e3c1c08541055e32fc1228705018e369a18cc5cf14ca2a443d040d193a620b41cd86b901a107fe3f087dd03fe0bd2068c39b01a209141c7838114ce0aba15ec39b07de0eca068c0d1050a2a8415e8a95147a0bd44df8319147b190c31c88a708c90c663f087dd0d3a29aa15ec28515420e541c7863f02060e2431c815d01a21b6c04a87df0fb618c42a082bd106e2964340831916be28f45a84a598fbe1f6c60b8c11147b1c1451e4319850a2a8431f86310a821b6c06883890c720e540ae838f02060af441b819913a6042418c48378fba1f6c52d8a3d197d0c663e88aa6857b02543ef87dd0fb61f445388a2915ca2b9c56e8a590632173c15e86810a9e20dc3d04a8983320b242ae80f315121cf2553c5cf06361e840a48a91929e20ce479883294cf1b3432640d193a620b40684a5d87de00c252cc7df0fb6297251fc0950fba1f6c31f8631072a0e3c1c0854114d6040c157867f048a296c65f8ae7147b03146d340d187120e6c3ef87dd0c7e18c41c780d10c9a1b4436682790dfa294c1d683cd000e02dc2a049d387120e044e98305141b1b3c51949d38c720e241ca815b105a1f6c50689d303f628fc51e851d8a3a2d6459e8111160d28fe1cd8631072a0e040c6801b010e0f3c06f8006947b347c0078daa8a3b14745cf810d18f128ce1cd864c941b1f743ed86cf0f01274e31c8631105a16cc368839b0fbe1f7493786f4928f0e6c244842691af0eb4232483b8fba1f6c3c147f78fee20ea416c82d008e190c31c88a708c20bd44df8d82914f1f843ee8696904b209435f482d83de203a3f8c3ef005d1fbe04a87df0fb6320c3298bdc8a3b043c0858bb88397380473a82911c2d02563f087db0c720e541c481cb012a05745ae41e187de00b204ac1cb0fb61f8432183950726078405a8a0d012a0bd40278d1883ff1a744df8d3881a30e4c1c48145042902563ed87df0fc2333c1c4838f0fba334404a8a911b0e025632181cb01a218e422e84610cf21f6c3ef87e1199e0e4c1c08389071e025405f81e126022b8c164855d072a02d450687dd19a20c6c2e781970fa218fc31886db152a1e844a387ef11d624b439c86ff0a8232ec28d851d1a66340404d862883c31f6c3f0801503fe32cc51e8ae30fba33442e7831b0fe21f7c667855d03c11fc604a80bf0fc21f6c31f8631072a0e3c1c08109031a2ef408688a7198907fe0688095017e1f743ed87e119a20c6c2e787df199e1f4431c8631072a0e0436e855503fe04240c68bbd021a33142da85b10ea612fc3ce894b0fe2235c27841ff8fb61f7c3f08ccf0fba334404a80bf0636173c31f8395071e28cc2aa81e1832e0b2407b8a3f029103460f087e10fb607fc6628045012a03443f087db105903462d680bf0fc21f6c4e9863f072a0e3c1c08bd902062ef457180c10186091465d80d1055d20b64e9800683ff07840228095017e1f6c3f089d30c7e18c41ca838103fe17ac2f785e919522ef465d81910912107429f41ff83c2042404a80bf03961f843ed863f072a0e3c0818d19105a2b8a0f0c095017e1f843ee87db0c620e541c78381031a2ef40ff8cc5021a28f457180c1048a07846e2930b0efd07863ee87db0fc233441c483810ea61d7c0f0482d8fb61f7c3f08ccf059215743ee8cd10636173c0cb81cb0fa2190c1ca8393029220b43f7881711d603dc31480150136299a0ffcd590fb61f844e981ff0ff128f604a80bf1519229e4538a3382062b8a453c7db0fc20e043188095017e0e540c68bbd13a618fc06180c11976091426580d10a81223618d85cf0f3a20de4b6873883ff1f6c3f083810c62025405f8395031a2ef40858c7f07120c142d380bc81a31c8432640958fba1f6c3f08cd10636173c3ef8ccf0fa20e3c1c480950fde251c068867912de1e845198c3081a320dc0e587e10fb6274c321863908c207fc02380070fba1f6c3f08cd1012a1fbc41681cb1a3603445528ae283ff22343ed87e103960e241c98215182a18e4321883708c2274c1ca804d03fe28346c880b1008e001c0fb81f9016e089c1d88dc6911b1f6c3f080950fde251c3ee8cd10636173c3ef8ccf0fa225bc3d08a3d186120de0e587e10fb60e4c1c482f5028a085460a89bf00a634e23fcc047000d0ace01f8006812f36e405b8d98812b1f6c3f080950c3a30c204ac88d106e205c3ee87db0fc2334418d819703961f7c66787d10c860e541c982c305662b8c3fc86130a9e156465d8c8f151a036406d8bbd048a0cf41bb817700da02c45068095012d21fe31f8395071e035408140958fc21f6c31f838f06c2090c04a8bf902ee00a45de80d925b1025e3ed87e10fbe333c3fc8559191e153c65d8613102e0acc57182c3111a20dc3ee8cd10636065c0e587d11a36036406d8bbd048a0cf41bb81770486025c5fc802919d11fe63ed87df0fc2333c16187dd19a21b7c3e8892d0e721cf440b82b315c6099c3fc8d870fba1f7c37e8395071e18fc08380150dfe23ac45387db0fc233442e78197199e1f443188a53074213e46bd887f075a323c52f8023141a129c31483e30a260ee429e8cba90ff1f6c3f089d305ea0ecc027802514191fe60e58d1885670b0c0cb855d01e5072e3ee87db0fc233443ef8ccf009221fc57181990aba0b241598a590566) (q (ReplayFast.packedGroup 6 0xba382cbf9244e1f6c3f086a9042e01ec56986430d4e18c41178497008e0e041c782ad072a006c31f863907260e245fe850b0e0a056c5ff81e315811c161d8807b0fbe1f7438282450e0230dc5c48c59164e1d640858dc48e0b0ec43ef87db05221c1c3828db116be320c0858bbe97ff0e7431c8631088a4a5c21284cf0b6522d63ed87e10d52085c45188e7109622d40d84ac1880a2b02569ce7915a6385a5fec7db0fc21aa410b86a708ce489c56183c50522072c45188e7109606c40e18dc88fff22243ff47fd91ce1ff25fcc6430fb61f8435386310d5208bc24b8bf7873a19325fad24107552fc628f83c495832b0452f4b518b161322569cb5115a52f8e398870c95832f8c5604bef8a160a143954bed8b52109a5f3c86b24bd2f961e2870d114224964868924977b2ef4701493f921a24fa5f1c707159d2f861ca86310702063c05b819097bf16b403d4bdd85222b3a565c7e10fbe2b2a5ecc1bf25692b267048df70a2e37fa560c7df17b21f7c56492a315812f665648c8b0ca62f824bacbd912ea36ea5ecc58b0b0e36e25e8c7df0fb60254664865317e92f3e31c86310b6a02ec2d74aad955a2aac3ee8245155a1d646284bcd8fc21f7404a8cc30eb231ca5e4c57309912f160098e38978307b434b475d8eba19225dec6730c912e2e6a381b496f716246944b698cee163420d4b638ee224f6918893c96c338447298a6f1b692d767218e531b6a162c56b4b5185de36f258ac29115cf0bbc3f54ae395c62c547284ae395ce2b8a5a2c21706612cf610b87ea96531f843ef8cb70e06312258ace430a36365a573c5170a3e366a564c7e115912b5628086f494972b546c98a4b052637ca572ca5f0fc21f7c558875917a631ec32b8c6095631f843ef87dd15612b8e73685191b4d2b7695783c495932fbc9518c8894bf1f7c3ed809514be2b2432a8c9295b71dc495d84c895b3147c91b4763816e05e4076475d8eba1d8c0914ad7a50a1322567c7e10fbe2b3c6298c3b0ca630f2468c8e711a2132256aca4b05220a5c6ca4ad39c02072c3f58e16959f1f843ef8bcd179e19445e44acda4fa06ca565cc491796194c6254ac98fbe1f6c52f8bfc958f0a3c9294ac582f2024245cc8e7085222e420b4ac3a4d206d2560c65117e12afe7448e6d152a38da55ec29106612aee48086489573142c1e24ab1999a2fdc32b8c8c955f380c74082911c312ab63ee8245186a1d5c61c4aab8eca1d7c0914aa9885a36ca553c42914992a86038807316f92a263248a7da46a0f02535c197058a03da52dc01f0482013454e46eb8dd6193252cc2530161294e303853c949f12f412d80b2947f0cbc3d64a3d89564bca507c4b30ba6191a35ec7d90d7903660d080d90321280e25d80b093ab1f7416b86f10e9905760cf815c93a70c6c3cf49bf81b60b3c41b497b8c5618bc230492f8ac21814256864691f718a453e8176915f065c18b804d02992266138905e900f0b242ae8629100e03ca41bc565020520d63698780905b0ae40d9481d844e07ea40cc7e10fbe49fa163c2c703a1202e36a923e9013111401d80648d67489c6b1461d8aba12a4123819b0ca2007c05183e71016225c457458f817629a2091c1230fba1f6c1c783891b0e0a0c6af8c3304e2359a250c5c914ed10de48b815991e620220a4c2470952027a091c1230c9e1b6c3ee87db0fbe334c3f087d1072a18e41c48159029212840ae8b610b1e2b9c164855d0e7a24bc4988805122210dc527866a886f065c00a864f012a1f743ed87d107260e245078247095225cc21b80a28b1f048c45581588943048c0ac8149002a193c3ee87db012a1f4402484a115ce0094507819b048e12a4051880911e6245c35e44a18092056400a81230c9e1b6c3ee87db0fbe334c04a87d103320b242ae873d125e24c440284a112f6283a250c7df02b2048c0a487e1004e19aa21bc04d0cf2085460c41598246193c36d87dd0fb61f7c66987d1072a18fc1c7810715ce056405f8a8882b30524091815907da1874529415982921f743ed8395071e18fc0838ae70c86101c54a863f0c6214fc3ef87db02b207fe366872482b31f743ed838f070220da0a4c7df02461f8433441238fba1f6c3ef8cd3012a048c2c78c9482471f743ed87df19a60e541c7863f03fe041c573855d05920e2431c814902ba01240ac80370db6275404a87d10c86102c20483a1152a001c43c8123016e2f04665882d0dfe1b3439c86f50e4a24b41d683c71292329c65588bd094216fc21b41ff871218e41ca814902ba056401b81090db61f743ed87df19a6275404a87d10c7e18c41c78015000e048405d8879024602dc6428bc11996040c4168337032a17bc57386ff0d9a0b242ae87390dea24ac2808955074220d43598173192a030c1f781fe82931f743ed81490c3a30ca0ffc53f197d05263ee87db16c21b6c3ef8cd3012a1f441ca863f071e099c1618a530dfa0e840a48ae7020e00543598c95075a05140ff46b3894a19442ac889883ff294c1ca838f0c7e041c3ee87df0dfa1f6c5b083ad004a329c507804f140601ac0ff41498fbe1f7413386f70d9a1b3c5298a950dfa0c4c3ed8cd30586065c04a87d10aba35fc6b38d8f0ca232541d68ca7028a173451f8d83017e1acc33980f30c92207440c88fb11e624c44918893105e24f41bb814905d2) (ReplayFast.packedGroup 6 0x2052413c8e7104d204e4738812918b245446248bf922a22fa432c91510c9217648a885c91bb24c446e48a9926222a243dc93110f523964a488e4917b252445e48839292220a482c90d1239240e491890a91ff24ec48248f59272246a477c9391205192647f86488c5323d431448ed91de18a2475c8ed0c5123a64758628912723a4314437791260dda448c89106ed2d861cc923882e706540b94175832a05d2050c19b014105de0ca817681b3182406c4a3f8fba28fa52cc1a314b1280e0d18a02906f068441b4149833605224b9c7d912e52d761cc9308820b159c082412f833a04ba549c4b315252d461698b64816b068c05a40af834602ba059c1a301650ece1cc83b28163068c0584157833e055a0aac19f02a9056e0cf815a88470e742114191833a06420c6c19d03190ede1cc83b689bb0e7c26e44db873e136a26cc39f09b10ebe1cc83ae879b0e6c1e643cb87360f2a26fc39f09bd13861cf84e088430e7421041078342041a080c1a10201040e0d08102884b0e7421247af8fba1eba3a8c7df0ea11d3e3ef874e8e9b1f7c3a6418b833a062a0c7c19d031d1f3e3ed87ce8f5b1f743d647ab8fba1eaa3d4c7dd0f51213601c884c949f068c5274a078732281a4dfc1a1137d2c9e02392c8911f0ddc44788519262214244ac3770c524d2444a4ae78b12106a445c88b06ed2b8e148884495a70ddc44b889495930a4447ec1c3159923e601a80a500cd21be35886a8879f0e6c24983ce908b192447c88fd12762434422886f03662b160d38260958300f456248b58a2e22d24aac42d24a9218e4aa886294fb111410a490180861ae240ec03f103922d62c38cac884f0e7421381310121227628c9236909b083c0fc483fa486106a41ac22703791fee32a8bd28ebb01ec3adc3030fba1f6c41a4395807e024200dd227072a49c400d43b1a46621aa00dc01b244e0e543ed87e10d4e1aa43ad87df0fb618fc318838f07020aac29f872a872b006c32187db0fc21a9c31886a9045e125c023839d08ce489c3ef83951a8a37dc1d8875d017616a4334864d07a20f0444f89230ff6213436b883f1c19213610b81ed027a057c03e483f8fc21f7c334883f07a229f23aed227072a37dc3ed87e10d5208bc00d86430d4e18c424b839d08ce1f746ff8ac9078a227449d886b11961324262857309c61d7418187828ebb37cc3ef87dd1c1a2aac13182670dfa1b6432643b18fb61f84354822f244e0e5400d86430d4e18c424b804708ce38046f9875d01760ec241fc7e10fba1a5c5de475d9c1237dc3ee87db0c7e18c429e8dff15920f1444e893b10d6232c26484c50ae61d7413182e115561e0c706475d89c61f7c3ee82670dfa381c39886e319790e5632187db0fc21a9c31886a9045e125c00d883f042e0e547288e531c220a440da884d108a222449d890110d61d72455caad05c21faa3aec75d24bd0e5632187db0fc21a9c31886a9045e125c023839d003610741ca483f8fba1f6c1818bdf0f050e5600d92270fb61f8435384670d52085c1ca875b816e18c41178643092e1c1602383b1873a001a1caca4b15c62b0a070c1bf0361006e32187db0fc21a9c31886a9045e125c023839d042e119c91387df0fba18e41c483810e0a006c9388a67076237cc6d78dff1c0e038436983051c1a16cc1ca40e18fbe1f6c1c783810e4e1c9407082aa87631f7c3ee86390c6201ec1d885b31ae6394c7088db51c9e390c1cac2ef0b1631d49478c7680371c141ca87db0fc21aa4117801b0c861a9c3188497008e0e7410b8467244e1f7c31f838f07020ab43ad8d451bee36bc33483d10782227c49187fb00fa05846c98007017214f407588ab020d1d6e38287db0fc21aa410b86a708ce35cc03d88b48e0b190c3ed87e10d4e18c4354822f092e011c91387df0fba1c14938875b1be637fc41f86d30e4e1c943bf8781050a142c451c57305c249ea41fd2711be637fc6d78e01073a1f7c3ee86430c7e18e4318838907020c1470685b305de162c2128bcd18ea31dc328928f18be381c20283ad0d9a1bd23add2270e0a49c43ef87db0c7218c403d83b10b6620fc729875b16ba2fbc5b0483f80f61f6c3f086a9045e489c38292710c861a9c3188497042e119c3ef8ac10d9a228c285872b050a06d45c58845127620fc5698e791c2e2b9c6de4ad387a2011c1d881f903fa0f545698dd11c1e38cc9258b1584e206a2569c39d0c7218fc94048a38fb61f8435384670d52085c38286430c6208bc24b8047073a18e4913927100f616cc21283b103f21d9c3ef863f15860f14142889d11461cac49d88e70a7e232c42581b115a6399c73c8b511b792b4e0df804700f6071c569839d000e03540154ad39a0233bc5a88d0e95831f7c3ed87270e4a28f6142850b15851c1632187db0fc21a9c31886a9045e125c23392270fbe1f7431f838f07020ab43828df71c1238045fb8a3d0dae1b3c29e8dff1592381c69487310ae632dc6258cbd0f0607b434b8c0f0d022aba51ecdaf1be61f7c3ee87db07120e041828e0d05de2f5c6ff86d11c0e1cc46418c3719021c1c3ab8c7109aa31d2382c7db0fc21aa410b807b0e0a22d67288e531c222c546da4705a44e1f6c3f086a708ce1aa410b822f0c8618c424b8047076207e403d839d15a61c1474688b507820f4495683dd147a1d9c685875b17b2))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc3ad85b089df18e431884cb0b5d03460688be1097e2f4431c92710c6220ec2d88043028a115c00d9227071e0e04156864f0726078c25f839b0c7e18c400380b70a82292c56584ef1bd6003c69e44ef8a3635521d5c4ef075503460688c29114d2fce5f98df0920f1fb44834c299be2083c5f9c00f1a812f860688d8f0c9e1f7c1c9838f07124a847368be11cd61cc400d8bd11bc209ec70a827118520fbc68081eb03922f1a5f0c80f0fba1f6c36788a703da1e025e8d2710c8618e43188145107611742d88aa3860621323f7c7311cbd07be55187ee81a3203c00d80d1114e07bc97b47ef8fde2aac5e84aad901e1f843ee8bc081a3203c3f087dd17820342260c1bb149503469388753179e006c327880f07260e3c42684c1155a03445518bdba44e078a551c7e10fbe1f745518aab0eae31f4640865317b52a8e3ee8bcd1546194c5f9875917a92a8e3ef87dd198e1d6463a40d181a22a8c6414aad80360e3c1c08be1044e021c1568113155a037c5254aa38fb604dc28e8aa31b81320e3ef87db19922aac641528b9c46004c6ec4f859f0a1aea940cc43078949c6938801aa4ef0f5454452718fc21f6c24386a6a4df0abc0dd483b901e1f843ee8bc11075499e27684c2906f083c01c81f681ab0e3c003803101aa20da930c95311d148d691a870ea4ab356432f524b8b0e132256bc58715ad490e3859235924a49726e8d25904c11c86390923499f737440058cfaa483010c18181faa47f0e840098d448e5714ec3955237a516098291ac38f07020aba918d2b311fe197a915d277082d3e16489895a9df71d5c9224e518e62394271fce591c7e0f547114ee99ca638e41ea8e789a0b00ec225842299e73ba468281c319e53ba60e081c91c0139d6168874e9ce7066c47688eb0fe60cec050836d01ed399e05880af04ae00c2726c6350c5a15ac2b282d49c871774190815a9c6f17442da4e1d86aa063a70bc02905b2041a708c4fb07d6051a2d5c6d70b5602ec26f4e0f8122022c6fbc24d016937ce28b83c487630ec41304dc592a64b7a6e1c51b098936f614881b29b7712bc9894db5852609922c7c39f0b1d09ce1cf82729a6706340484d319a6634c41cb4db384664b6a0d7c291035d36c614882608dcb1cc43724dab89da415a6d3c433085a3e126d2d22f0c921f8c9578a8a9b3b24944244c338a2e30ca6cbcd230e79365623784169b2716249244c998a3632626c8c517078535ee2ec84609ae712bc1e548e391c61ef26b6c12b000d303e2c4922f0c921f8c9448c0e9acf142c0894d6384b602326afc4b714b135661e8850b07992b662378ad89a8f0b343e282ae9a8b3ad400690369a5b1b5c26f84dd0a461652647c481191d347e3c3877f06461eba68dc1db00613466168874c9a2f02e480a4a8b88de2a2a61bc01320e10ad626c850b186d0ac615a837b05612a2e54583c09a0f0b849394cef85c2497a676c4f9028d33a627b83b6987313dc61c4cd38dae4b52668c2db0e99167e0ef874c8b2b16542cf8646999f0fb41d94ccb852e0a447eb4cc589f20eda65fc6d709c12b762378adc9977099c1304cb3883632ae96884c69953004c8364ca783b60fd41e583cd006212442b2854097fb16245fe4ca585263182650c3ff028d327627184c699330a5c0674c9587de051a649c2c91129323e1f483ca991b0a5c0da4c8ba632033a644c83906ed321e2338c24977b2ef44934c3394aa30cc0a384e31891321652a83c298ff10b45264c79828e0ecc2af85d90c8d31c66328ee9001a4532632c01300163bea630c27104c131761e884e3028d316e3868657036530f61e88c3d028d315e1ea83c298a310a4627c4e3076d312e14281bf03751b9e39886e698932ef43244c4787660edc1e884e30786310e58884c4987f00f40bc8088987b138c2624301859a0aba17dc2fb060130ee2338a4c86030c041cb47738ee61932496c92d12a61e7261cc455076d30de0a38c3387a20f0a618cecf001a42f2615c5170a3642fa60ac4af182930963d886ae983313b481b4c1584b24c4a437c7b110dd303e52d841b180f142c233811297ff16241e583cd08ce142c5fec41b25a2296a5fcc23503711e9636787a50f092fbe01b8bed8732001a5efc39910552f663988bd7a56624843864bbf91e225725ded28909892ca601e86b89517105c1e8842907652a0e968841894d70e6c53f4a658866105a45dc26510e622ea384c7b10e11296e2c484c893a711bc1e2496f8d76252648988ec92771c3c26487b10ae61e1a07fc19701fd109e02284269273129c52d488d8faa2232403c199100d0c660cb831890ef0c4c43b49318fae2a2a178c2cd05e1248e0cb92c08943155c250491d808a2fb248dc55714d524565948094921b1f544e9490b8fae25ba479c7d91505239e0cb8a6482531f7c09448c7859a4d0244bc7df25d51cf63eb873c8e771f5c39d414b832e052a0a6c19702991eee3e987ba8f7b1f4c3de47b78fa61eda3dcc7d30f711ce63eb87388f371f543cd40a38336028a04fc19b013d1ade3ec86b68d7f1f6435f40f7833203da079c19901e503c60cc80f081eb066407a479d8faa1e723d0c7d50f411e663ea87988f3f1f543cf46bb8fb21aea443c897110d218644b8860915b23cc463488991e622b241cc8f3107121ce44488729053222441448159112) (ReplayFast.packedGroup 6 0x1e0c17081ff0c961b3c0d880db062210d473092ad0d4e10a461d44358e621c0c9298e1a8623394472741ff8fba03542b987db0efd035602980d101aa3a140d881ef9466006a0d8c0d10d9e1b4c73e87311d010356328805307a2036c06a88f7121206c434340d580a6036c1e880d5036310a41d9812580a605cc00d839b024905ce732842d1c7104960b9842d0c9a1b3c36981251c6505ce32686cf0da6397c092c73114c5036e33a8e650036489c1cd8dfb0c9a1d7436780da81ab491c0298e650ca20f4406886430c72035422d814709c6049472f8a9524ba07bc72a412589c61f7c3ed86db0e621b7c73086d30e4a142c0928e55250a130a092c7e1071e0e24265827d185903560298e650ca20f4432787e10fbe1f7464d925d07664a0c71f8e23079a142c06a8e550dae202c26586f501b71fbc73040d58fbe1f74261926709c64aa472f405387a203443f087df0fba190c31c86310ea6035404a81b10ce6014c3ab878b01b604940b9845b193616bc0ff9247151e397a0ffc7e10c8618e4068845b0c62326c2d780950fbe1f6c26784ef0e4a325c38092471cc105ce0a3831102e6497494184e307422a540ff850b0986491c72a41ff812a1f843ef87db196a1c040ff84c7157d0c463a986390c6216bc54a8173a48e397a092c0d10fc21f7c32186390c62330464f8bcf0b6a11845f7845a81b706c4029878b01aa02543ab875307a21f843ef842901b633041d986390c6216bc3ef87e1139e19343f087df099e1b441888cb081b7014c0d8868501aa02543ab87530fc218e431880db021216d45e68c1303da203a06dc3d101aa10a402981b1076619cc04a80db0bee049404a8efb1c4504960d8864f07a2035421480530766025406d87b314c61e2c3ef87dd0c7e18e42168e3f1cbe202c3668ad481b706c41e8842900a60ecc0b984350ab2127c3c887d111d2036c95f8124886b336c2168cdc82e72aa46dc41258c721d4c31883d101aa06c404a80530eae1e443c981250b5e1e2c32787df0fba05cc2168e3f1cbe1b4437a84ef079905ce31c86310b5e02543f087df0fba1f6c7118e3308661b4437a814b09de1c945a7870114c5049621487e116a60ecc0a584350866388a06dc1b100a61e442ac87d1093e224c53c88f108521e2c06a80950eae1d4c1e887e10c7e18e431880db024a16bc5e683b3023a298c5d987b50e0205cc65a80bf0a8104961cf80bb0afa0494003457d885206c4029878b01aa02543ab87590ea60f443f087df0fba2f341d98a630e0231bc26a84ef0dea31ac188c3a31c65036e49a895d012a1bfc39c835f2585014e0d8867301aa02543a983d10fc21f7c3ee87d10c7218c46668559062216bc6618aab0bda25d447b8c7d0212242434386890852127c2df83b301b61bfc0298b5b023a15f45dd4053832e0c5c029880c8afb1f440ca8345265d036e3f087dd0c721d4c31885af198616fc4ba8109012a17b43ef8ccd0fa218fc53187b50e061c0462a8cb90a8202fc06d80e315c22eec0cc81730fee18a2188c7dd0fbe1f8406a8ccd13a20f440d886730622193436888f712121a1c21483b314c61cc472f842d1c650c463ee87e113a229ca0d8c0d507a2034472e867703622ac40df83108363034472e867701aa02543ac87570362195c18841b18036034472e86770ea61f843ef86390c620e3c1c08cc118f62aec2d78bcf0b6a04c4439880b1d0238646da8da1244e14c415680ec81ab035432a81b10afa19fc33b875b98764a7a2bec677062303444079227042e4ad470140d5a516034472e867319ba1944252875307a21f7c3ed87d10c8618e431881b10d021e443c9878b0cfe035472f8c1705ea2a5492e814708c239542d7928309c601240308cc916be162c2be814b098a4afc2a688e88363193c4538bda81ab034472e86730eae1e2c72f8a951caa49749418c9d028d03463f087dd101e49c406883d1153e035472c81b11cca1a5c0f688a714be2f6c57287590ff506c600d839b0c9a49c406a883b0eb639847098dd9153e396406887df071e0e243678e5f04f61cc413888a7185e2f1a0a2c2911585035694f80d5028a115c2148a9f07260e3c91381e30362119c06883d106221d9c0078d268ecf03441e8929f08ce06c49138a9f07260e3c0f181450852203c18887e10fba1a5c0f68bdb14be19e40e18a4d17a619dc1878339185201ec08482f3258a220c4a289570f3e18443de4311871e0e046e38a4d0cee37c43ae82ad1b922f746f540d5828a2a7c1c9838f244e078c0d8801b073603441e892710c8618e41c4838108ba00e41888dcd07be33c406a83cc862305142149227253e119c5268677002637d41888e3883634a7c2338a9f03622b2c5568a4c8363006c94f8493153e489c7008393071e078c6f28467101e085c3f087dd028a1a5c214876717c222cc91481b10fe233ca565ca9f159638a2188c31117a12fce0e181b097b70f443ef87dd156219543288bfa953f03441e88a9e81a32f6c0688819003503460688d7e97c349c472c8417082a19dc2b9883b1cf12f6e93887e10fba190c31c86970d2a083c22e4acba4e239643f087dd085210bc34e820f1a692ab69388e590cee39e49138bd1062238020f7d283098d0346556884d24e203443ad883b0c9e229c0f78bf2914f0e4c1c78bda8eb7006c40586390c62)) (q (ReplayFast.packedGroup 6 0x2ddc583805f0636173c4fe814b0c3a20cc5d2894f075a1e7436e8bae82e321e43ad80d10c8618e41d582b708c2012404a81230d021f6c0b88b77160e017c18d85cf13fa052c0a487f3106105c62ae82c90332190c31c80d107560adc2308049012a048c05f80970cea1f4406080c3048a133402f81ef048e12a40a488050fe6348c0b892350e7105c63cb8795112205c447641ef8fb6282c39081ee899b190c31c80d107560adc2308049012a048c340805300360e6c3ed863f162e304418d85cf029620c441987f3129e05243ce8a010db61b7402a8c0d000e133428148798c8618e406883ab056e116c1d08461009202540918681017e006c3ef87dd0fb6015c030805d16ee29c450080c1018618741228c1118061c841e383ad0dea30240458c0d00e21b746a7475b8c720e2408483b50c8618e406883ab056e116c029801b0eb62a5443c888d0e62036c745488d8036190c31c80d107560adc22d881900a60e6c94e8e7890f3006c405805301b63a323adc1090246014c3ed86390c6216c428e82e1111a1d6c36e8879012e190c31c80d107560adc22d867500361f6c5ff8589075a32ba446c09707561d9c05f8675003618fc31886ff0a82044c2338417116e49446da8e150a362ff23adc639021218c42d8812300a6025c3ed875b0b1221e673681ef0da639c23adcb5915be0b242ae888c875703446c142f591fe248432f8c4b0e190ade3b382f480a71f7c3f080530cd2006c1fa881919f6014c3ef87e10cd2006c1fa923e8397244c4994053812e19dc00d80d1056e202c0299227101e380c10b92b3155e48b2029c01b056e202c0e58053097e025c33b87df0fba1d6c43c8abf1d1210b436883ab0de921e63ad82b7012e19dc00d839b244e203c10b864d0da2381c55e8e1a8eb71e2c15b81cb012e19dc029801b1016025c3f087db071e0e04913880f042e1a9c23382ad0eb6382452692b50852298c0e382bd1a151d6e09187df0fba1cc462c8c910e0e0f1c65e41cb80360adc40580970cee489c4078e01042e4acc0e5922c856f0adc3ad4413a45e1f8c92e9283127a104a15bc0970cee0adc50b8096856f006c04b8587155625d45359227101e366c70a8dff042e0ada3adc0970cee1d6c4ff809701a2190c31c846110f2491a50bc7e10fb64aac353487990f2313c94349ff8cee03441c9838f07120e04734926d1a611d6e06880970cee0e4c1c783890702161c7348d3108661d6a4e8c0d11cd210b471249cf883624f6233929302251fae28f829710591d761478260812f489c04b472b8da628ca04bcdfb0fbe1f743ed838f0702006c1cd8e13012e3994326807b0eba1b3c36b8303248239841568e5f1caa1e0c10b82910ae606d4122884b10924a2492884c9098e0984380926a812f384c00d8dfb012e202c73082911279025e4e787e10fb61aa400d8e13017e37ec10b872b050a1fac00d82ef1b72025c455c04325ed1cae31c87530c6216bc3958e61052222aa395c7df0fb61caa4e7ce131bf63664147893d81a2397433987e10fb62d14354490998ee042c5ab49018f1624f43b748b18cea4ad241dc83b193d229e0e192b490ff2424458487987260e3c1c4838110f210cc695842d10f30344716842f1a7120ee3ef87dd19461a04602480d807e07da3fdc589098d1fc669188ea8fdf494413043ab89c60eaa3dac3ef14ba21fc1e647b382be085c0484767812a19fc0914687808a16a421240c5972a2e140628a348afb1d5c5cf44ef808e07e2265c03b000d10d602381fa87c300ec2228422877b19d452641ff8f2e22520d8c46f151106be237922a82e721e45b041258a2e312206ac7010779014e00d83d10796014c06a83d108ce03447428e650cea293421483b302e5035651986d301b603541cd83d1071e0e0491382ad024a292c480807b1b5e37fc6fd867517fd04963278393071e078c56740db8dae28ca06ad227073603541e880d10fbe1f743ed838f0702380c03d864d0eba0c0c02186cf0dae490470c8e81155e0ab43c181f91cfa39a410b8c5318b22b3c2b981af16a2212c61192890dc6131a06ad22703fe0e6c328809501aa17b42b9864f0cae156402983d10fc21f443218393071e078c5ed85c1099601b41e683cb09de06c406d8125028e285c5308199086a399468783e1003e18a44ff87f7016a02140418b6117862dbc266834302ea162473844358fba1f6c32687830d9e1b4c1708303086a01ec70441b181a23a140d8864c89df0f44913864f07260e3c0f1802f03fe0f4426583cb007e03441c98389010a029410a81f689970354913864f07260e3c0f18bdb0b8207fc1cd8651012a17b402983d101a2190c31c84ef079a19342658125057a29743f8887f08c201540034125a44e193c1c9838f03c6195c32880d10fc2190c31c845b024a2fa2277cbdb0ca202542ac86570fc21f443218393016627fc0cd84a711d223c44a9895d0f7a1edc1ae87310f39133e1a287bc899703440d88e8489871bfc3dd43118da615020ffc0d50ae61f743ed81ff06221b4c3bf431183fe193c02983d101a23a147328ee901b60e640a384e3076610a45398e531ce249745269283077613120ffc651012a014c1e8864f01a207fc7428ee91d1a036c0a387310e02138c92e8e8b25062a542628e7083ff03542b98651012a014c3f087dd0fb6) (q (ReplayFast.packedGroup 6 0xe6c1ce84ad092d2af61cc839b0c5e18b42024ab587320e742ef87a308b507a6166824b036e07a2558c60f03212abe2c584c6955b159c2af83cc9557010424484228d971b2c6b993129553123c21142a3854606f254fc51909892a5625d80b290ff0d64307818e8d17105c43f868a951f17543d64a8d8f5a1bea544c2d104fd02161268085016129f63c187870d9e1eba53cc60b14e30d4c3e74a6b88c60edc21283b30ace17fc2e884ad0501298e1e5811313df17f44f74a618c12387252fc78b0dd129762c38cb2949749843ce4a178b0e131a373c5e102b9014e26380530dcd118e023842288bf118c31b845e941f110c53e49e78b0e279a505c56f1c2d247e01f8227123e2072504c5a7197d28060fd831f03ed27fe10e8259037127f60ed81b893df15841c949e788364b4426449d1845249023dbc7b71ce925d6106893d85f207e248ac1b9122a07ea497c44107d60a0248fc1b9122b07dc1a382cd112d241e0fd889703ed038e1a880e30c120642097c229122a241c1a5812f032207dc0de81b9053a225a483c229122a20ec0fd8351120d2456306860f0d5d241e021818e912f094418f827e911b068c0ce8227011121e628c8cac90eb177c3d5483b845206f240cc6090315203e06783c5102a2292406c55f0c0a0a02405c7c10e491f9635486af182a06e23f0c5a708491f7e1a58603026206323eec035014a23e403287db86560ed2057c0b5015e093440647d19a321ede38a864c8f6b158c3a74533817214cc36a84dc8ecf0b6c44b475b8312080a39bc0d702051c8616186df0e711bb630386ec8e0f023c046860901c60d4401e818c8ddb0d4c39187ce8d6b07ec0fb831f04a60852359c4430845191e0e3865f120e06ca321c571020518fe3d6863990561eba318c53b022518762b887508b771bb43264595845220da2bdc4570765144601c81f7069207e2287c6c10d5513362e985d909bd1306034806504a602ca218c45908571b0434c43c183b20a7c0dd4019803231e21d5c0191a590e5e00c859485f7006417d43938032283a1c7c019125d0e2600c92fa8703006458542b780321f92140c0190c8d09fe00c839684f70a041c1827e82e703ec0b6416f841207da091c01903ee06e40de8209059a0e5a06dc573164d03464848bb6812f043459d407b983a307c3ab8c1a80a74a2448f401b88ce0f0200cd27102de00640b981228033006405b807b0d6500666aa8019012e1f7c3ee801b017e05bc029827b1979025e0b780530756034400c80bf00361f843ef867f04f632da02cc5fb068a21d2029c0531b1e0eac0688767056e1c1c288851b0dfe17cc04b8431086610ac00c80bf00a61f7c3e88393071e0e241c080db1a62274466f88f112ba016415784cf17110ade28580530036130428782b71016036c74642b79ce20adc73644c180a6142c26083ab01a21d9c2f98097086210ac3e888f112ba1eda260cce519c60ade3ef87db1569036e06d801a84f70e6c31f8631253a0c4432640598c620e040c8818d00b22d82068c019056e1304321863901a2116c00c80bf00360e6c3ef87dd0c7e18c41c78389070200e400384cd253a193436986cf055e150413d83cd244e0eb45258c4518b2308c3718d86899b006c40c80530af606fc3da84cc8af70eac04b867500a6203c9138217256a3832260c053003615ec6f884c110322f12260c0530af637c400d84c1057a2f122bdc019017e006c1cd87df071e0e0432686d3055e31049138a4a89830e4c00c87df017e014c00d839b071e0e040f58beb099a193436982af09823102266ce791a1e07246f842b7875603443f087df0c8618e41c9838908c2085441d401980a6006c1cd8019253a363a00cc01b0736006497e816e848b4c7c3de4019817e0e3c1c082af003602fc318863f0a82044c2338019012e0eac33a80530fba09147388e8d0a361c0c62689150cfe2932122c01b017e18c431f8541244e0e6c00c87dd071e0e243268a4b0d9e09f46c58701189a16ec61041ef96862e9c0858c6282e7006c1cd87dd0fb618e431880430c9a1b5c2d8878303e2203a0b8caeb16ea043c5b8416f80a6363a0b6c0a5005904fe18181f882474bdc00d40958a36312202cc7dd0fb604b40958782803302fc318838102462a3400c8191031a016418d813e80b30344321863907560adc230806d08b60e84024809502461a04029801b0736025c3ee87db0fa205b40308a2900b21c840cc855d025a04ac05d84a90c3a05245ac8783048a2204738857b0c5105b63ed8173162d04fe06886430c720eac15b8461021201b40248123012a014c00d813f0b9e052c41888330fe6253c0a4879d0db61b740b6805f0106359c266416d8fb618fc31c8a090b1e140a02cc059162d006606886430c720eac15b846100920254091868100a61f6c3e8875b10f200645248a2914e2065418d85cf0296017c4188833257e279c3f9894f048e12a40a4879d02da05bc1bb873711d1006643c875b01a2190c31c83ab056e1184024845b012a048c34080530fb61f440cc82c90aba05c40f7816d02de0064390831b0b9e052c41992bf06ee1ad44744721962e017c4f7401982de15740cc86430c7203441d582b708b60e842308049024602543ed87d1048e12a430e824511da1fcc00c80a2848b173c2e38b41075a2d2a0f7c3a10092) (ReplayFast.packedGroup 6 0x1ce439086db16a22c8204ec30f0faa1e240ce819f15fe0cdc0d189ed0fe201ec320838d032619141c8809d0f06147406a93130e9e1d445a986ff0db6091c3dc895712be254c569879d0582171c59085f58de62d2206ac07b033e068c4f680d51a1a007c00e8b3f0cce2c3206ac1a303420354333802a81ab068c0d0802c818f00cc00e8d0c813b1e243208633071a0dfc04e87cf0e9a1b3c3c2409d833a067c57f87f100f6068438c8717164a03ac06087c11b5101ee319819f06fe1d4c03d87cf01aa1c4438c8717013a031c2fa810b0f1f263432645f5833a266432640c7833a0684075863b070e1d4c3d681a30326067c3228391172e281463b8b35156631b461a87d50b9e0c6c06385510bea0aec19e8d9f0f16368c39f931318e6091c2548894813b1d4c319837f0f9e1bfc31d83870f5a06740c981a10af2162c2c2829906ca025c3ea809d021a1e440628b950aa21d5647588dd0a4102763ea819d034203ac0d18193033e2bcc4f58b231666030415d833d0aa214846cf88e111b61e4c3f3888b1126027407a4299833a067c3aa40d580f618ec1c387530f5a06740cf80d505321d56088810f0ebe2c1214cc7530c660dfc3e786ff0346067c62282990eaa1e4408689eb0952127459b869f165d1d561b2855d059218ec1c387530f5a025c3ea85850af2068c0c9819f0c8a0e443aa88f10c9e24d498987390f1e2254620810d13d6091c59b4c41834606744fb824717310a6631d83870ea61eb404b83650c660dfc3e786ff18820a62622c19d033e2e6c0868b38812f06740cf80969883068c0cf8791021a0d044f58b1b09521a8459b4791834606744fb84a9093a2e6434f8b9086cb06740cf81a11436043451a429986c20d7c1b285850af206740c9819f0c8a0e442ae875511e2193c49a891726261ce43c586bb1732043459b40d58ea618cc1bf807b0f9e1bfc31d83870f5a068c0ce81930c8a0e440d080d526262c643c88b97140a31dc5598c7518e61f5418d82c90aba091c25482990fce2b4c0b180f28f23068c0ce819305ce0bb43f8810b176a2edc4fd879117652c660d18193033e068459a8b5716aa27b45128b5305ce0bb43c8c7d50592157412384a915a60a6649b89190e721e2c35d40d58ea618cc1bf807b0f9e1bfc31d83870f5a06740cf864f01aa0bbc17382ed0f220a6454bcb5502162ed214cc7f10dfe068c0c9819f0fae0b242ae873b125624cc49b8a9712262b4c6208755188a042c2fc85f502ca27b45a38b4d053208f43528723163131160d1819d13f62b3c11e8bb30d422df2620c1a3033a310408589fb159e12745d9869f175131060d1819f13da2b3c24e8b530d3e2d1a3c8c63b070e1d4c3d6819d033e30ec4c68b570f1a1e445338e7a9877042c2e78bb68fe306740cf81a11482042c51247558fae0b242ae87f10e7503560d1819d0326067c0d08b97140a31dc59a8ab318ea1f542e782c90aba1cec499893512262b3c639869f18ce17e424e88f080f718ec1c387530f5a068c0ce819f0c8a0e440d0851d0fa6308c6108b97140a31dc59a8ab30bf6173c06a8247048608f46398bd500f64c4c33186650d4631d462f8c670aba007c25380711ce503560cf8b350c760e1c3a987ad18ee173c18d819d172e17ec1a281a11566068c50287d3032619141c88c3b06ee2b4c4af893725861bfc6208c732626193c06a8c750cc2317c253855b112903560cf8b350c760e1c3a987ad18ee173c3aa819d172e17ec0d08ab3034628143e981930e02157463688f10e7a129c24e878b18be035463383c71c9531060c98ad31232068455981a3140a19041c684a9159e2254327855d0e9e31d261dc19d172e17ec1a281a11566068c50287d30c820e340c982c505760b241608bd5186a31d46138c2f18e612a461d874f17c21bfc38d8c69258631b42a58bbe9877193c33386bd18be245c2ad88f0985f19141c88663262530b605087f3112130a606082bb191205da611c19d033e1d943ac80d0984306740cf8757012f025c5ce4c1f8346067c1c38391042a307601c8064983336dc68e84331b7d305e22283e1084a2aac1c483b2982b092410a47a58ba61e92609cc1920851f6e2eb87da9823065c0cd819513d2009457a4c0d8bfa14fa604c199032a14640654c05801e004c21d4c038bae056a5fdc82b0f9d2fae304818c97d300c4059406180c21b9a5f0c2d70de61d425eec253016913f627d84fd05012f6e221842497a70f34256811297a30c9413c4bcf82c203225e6c6d30f0d2f1e21284ab25912f1636787a30f092f0e1f783cc923b0e7448e422b8456087c13f4bbb8dea0b5c37d4baf841e21341cc8457024201a25d2c2e103f1203611781fa899b12ac36b84cd0dae32fc40684de973f13d40a34b898d6617fc2124b7787da19b25bac28524f52dc6333840496df142c6564b5f8f821a9a5adc2290d552d6628d927a969f1464147927a9697068c0ce848901152d1639f86f696830cec46a41758bf60d140ba4b1786361e721efc3df07aa33f2042c4b101092c2e16982cb03752b961fa83ca95c300ac01884bb14b12b7e018802b0ac212ec1404ad58006095c125808c959f091c25486bc9537192c37a86f906520b4c13f45478592157407a8a9b0141150e2a3862d0a852b2e1cc839b0c6a18dc2024ac3873e0e6c2b0853c957f)))) (q (q (ReplayFast.packedGroup 6 0x2c6c597808f1212025c11e806f093a352c6a987d50f8220ac6a8874d1a9a3114399873503fd059e0cf8059021a260c1b2807b0c8218cc1c6819d06fe06840b38a4b188a19ec6168b2301d603046d487c117f5292e0d1819f021a27ac58d806f0952091c3ec85ef06ca064c2ae89090c52220447dc0170141059e04e80590346067c08689eb09521f644c185ef06ca064c3528b2f00e224240b38c450cf630b45918b330182154447d41678aba059a484c19f13060e1c31d85c10b7a2cec598816b8dd61eba0b3c1a3033e27ac25482470fb219040c9864511e2224c31489171186220435e84790142193c32883b9002a1024595409d8346067c02c810d13d6260c1b2819d06c20d140b3816306820cf428e8b1b16461a8433d8b37188a12a400b854680b306740cf809d172e05ac63980590c730d141a0851d0d42306a02cc19f013a2cd40ce8b97136e05ac639879312120c6c2e781a11566016463a855d059218e40d18a0500f6064c525851d0bf61ef44ae895f11e22b4c24e823d1683319c3518c1a9497068c502819d172e064c350869f1836319c11e85f9093a2252267c5fb099d24b6496873c8f270e1c31d863e82d7068404e8ab300b231d431c89b7033e2cd40d18a05033a2e5c0c983870c7617dc31f8908829305ac2548247112a0ddc0a18159150a05240b080f282d7091c0b545f7848e1574164831b0bee05ae0b5816506ee2a1407945f78636173c25482470aba0b2444a8163100d016631c809d136e0684559819f166a068c502819d172e01ec320838d03260e1c31d8bbf0bee0b1415d82c117aa30d46138c2f0cf631cc28e84a90bf61e4c3d7874d0ece242437f8c5f0b9e156c02c479383422acc0cf8b35033a2e5c0c986db0de61bc463489090b92155c5254639813a26dc0ce8b9700f6067c1c3863b0faa339c31c89088bef02746268bbf0bee0684559819f166a068c502819d172e01ec320838d03260e1c31d839106ee4b7c0ac8a85176a254c62f879317aa007448d8c6916821ebc3a889090cc2173c4868c7309521a040518c01189f012410a4793813a31345df85f70346281403d8c2f0f2612a46394c4d936e06745cb819f068a0cf428e867b18692efe0cf809d166a06745cb83870c760c4c18d8c27177e24223c9c1a11566067c59a81a3140a06745cb864103260ddc96f8a8512a62ed462f8767168231a42e485570f2622525daca850ab623825a0c6db0dde24242e7879c8bef068c5028243048e2f546178c72813b01ec0d1819d0326067c3f8809d02160c344cc89fb0bee184c31086190aae15442ad855d17562ec45d18bb511ba30b428e8b5718962b4c121824716da2d045d94c4b8c82067416282c116da2e0c379876696af19041c6819d12be25443dd86ff0e9a1b6c3778b56985b1904319838d06fe1c5c5fdcbfb0e9923760ce8999033e0ccc19c8b870f1f19ec28e45f7833a027408581a313f60c343f8819f0bee2db400e8243058a1e3c28e88dd176612a454e819d033e0e1c1c88049009a08540b848dd834606744fd81930d3e1a845d4808f16fa1274550833519b230b23c7c7f1058a068c0ce810b13f60c340c987d306721e3a2fbc19d013a042c0d189fb13321fc403d8193033e0e1c31d88dd0bee0d7c15d82c905822e1c5da8b83185e2ecc254867b0a3a1ee437f871b176217cc3dd895d11e230ec5dfc6f10f5d1ee60ce810b034627ec1868641071a27543a78d1918762edc32786db0f3a25344898ace8cf71904319837f0e322fec68c45f7813a042c0ce899900f6067c2fb833506660ce45be8b870a3a06dc3508bb30f722edc352867b071a0dfc156467b8f823a0c33d867f164e491c73147b9870e18ec06ac0d50f5d17de04e810b11ba068c0ce89fb00f6064c0cf83870c761ee411e824716fa2ecc5a086a30d422e8c5d4851d14fa129c2fb87ad0f7a30ec5df4b578f3a2eda3dcc193013a042c46e830d11aa0cec3f887b901ed2d5600b80f6968319141c886652625238600f80f691bb06743ec87d7176630bc5da47b9813a067408587f10346005c4fd478f803a090c5a080f6813b18ec1c3819f013a2d5c3d687af0d9e1e3a39dc01508110356319837f14ce2fea04ec19d033e2bfc19b81a313da1fc43c4830f013a2d54164855d01aa1e0c39d864f0f7208f41238b1d0d422d4a3dcc55d05921f540cf838d03260e1c56989370e7a1b6c36f827d16411cee164855d01aa1f540cf81a313da064c322839126262d4c12384a915a60ddc54292bd12a21e2403d873b0f361cc473f87958da61e1239dc19f072219149898b530ca22cfc0d189ed0952157416487d5033a2bfc0c9867f03de1cec314879382ca03ca39dc641033e191431d85c716920eb422d8465080a00ec24392c881ab1f540cf81a313da067457f807b0c66064c322839106fe3a0c06a87cf0a3a17ec39d864f26262d4c12388e28e7706740cf8aff0bf61f540d189ed03261cec5a9824709522b4c44a89370f2a1cf239dc19d033e2bfc2fd87d5034627b40c987bd12b225744af8d2315a61cf411e8795163a23c4351849d168d03563ea819f034627b403d819d03261bfc06a864f0e7624ac49b931f15a608f41238b1d16a61a843dc851c81ab1bfc03d8e830faa067c0d189ed032619141c893131cee2d4c12386530d022b4c5868b13126e) (ReplayFast.packedGroup 6 0xd9402c8bc50db619e40d1819d0326067c4c189eb15e620342f7851d0fa6248c37786f116622c7c2de809b8aae0b046c6858d0b1635d4278816b11b24cc468a87e711d2026c07b4923833a067c57983450bde025c61085c112461e624b7c059178a04dc0ce819f021e04444c0880d0a3a1d946c64923848a251213ac19d033e04dc02c8bc5131a203428e8aff066e1fc436d819305ce308c17786f116420b0496f930f04e924260ce819f16a6042c5d948f794ce221a46bc01d058a028c0a08ad2910f19041c6874f0d820162406c63306fe299c3e74797826e1e5c63a40d1826e06740cf80d08f3b042c5904797833a067c54b4795826e06740cf8c35170a043459146e991ee23d437447938076109217ac73105e91cd635287828e671f045e64721910e254238ec03f101904de0ce819f026e355a35ec6c10d511a0624792c88c7f091c35d45bb92261aea2bec247095225ba0ffc55d192505ae01d844b0849059e39f8668828b1cfc3354059833e067409b80591aad03562c39246818f145c0a2409d8346067c2148c19183e01aa03dc07b0ebe1d645dc407b8afa2e5a02cc641071a068c0ce8193033e0e1c31d81a100f6016404e8111021e28444f480c716021f6412384a901aa059c28e873306721eb43de8b0512ae256c98f85c1061e254c48988930f3a1af42ae86db0c9e1d44581416781aa067c02c809d0222068c0ce810f13d2031c58084a90fb226040c983870c76059c0ff8acf122e05ac47841ff80b20274088810f02ce03540cf81a3033a27a40638b0109521f6403d8641071a064c1c3863b0c9e07fc37f87c10f5a3a0c58285c1061e1a0447488eb02e2254c691879d0db61d4458186530e422ba45a88aee83ff193c0cf819d130206845088641071a0e1c31d874f16060b240ff85bb02d717042de8b0502d62bea2ddc167033e068c0ce89e909521f640d08a1103261516475833b01ed07fe0cf81a3033a27a40d080171421059e0cf819d1302068450885510aba2bf46168b0281ab067c02c809d021e04440ce8981070e18ec06a830f06122c1457785bb0f5d035604e80590222043c0ce819f0bda14742f58af90d4a2bb419a81a1142226042f48afd185a2c0c1648613034627a40638b010952091c3ec86410326191495e83770c9e19445428af5078e102400a80f6818f016404e810f022206740cf80c70bda17ac28e869f15f1031e02c809d0222043c06a80c7033a067c4c0864507224c4c3c98b05061e17043ea864f034627a40d08a1100f619041c6819311e223ac4a788a90f3a1b6c0b38af5003e0f9c1d081ff160630bc3a680330f2a34320ffc6db033a067c320863b0dba142457d41678db606740cf89810f262c141c6838702ce2c0c36f828315dd03560ce81a1033e28442ad855d15ea059c58140c7813a067402c8111021e067c4c08793160a0c3c3ea81a313d20684508807b0326185424e84a715f22bd434f86a302ce14745768b03067208f416488e2813b016403d81a3033a064c0cf83870c760d9404e899315e627dc06a80c7188a0b240ff8615095212745cc8b910d3e1a8c31f851d16f2025c1a1823d0636238a0ffc05906ca031c622855d032606740cf809d15e6170c06a81ff0a3a17b42a241ff81aa01641b280c7188a15740ce819f013a2bcc2e1819303fe151631482c9034627dc00b83158fce03da0ffc059018e31140ce809d132618cc1bf85e90b0617ac5ca8b910d3e2e640ff833f062a1f3c38e864c862b1f0418a433f833a0f1c2438b8d0ca2395a18ac6410c660e1c31d853d0a8a1b5c05c878502d6137a0ffc64f013a067402c8365018e31142ae82c9033e2bcc2e1899300f61e4c04b831b125a1b6c36f81ff16fd031e06a819d013a264c02c819f0e6a0c5406385e90bda2e54616851c81ab067404e8993033e0e1c31d87d30faa147406a8b9c862b067404e819f15e6264c02c83650c820e342ab85510ab62e4c5ca8b8d185a14740b38c410f2e235c3a7875117c21c6c3778b7f170a025c18a82c1067e248a46bc167188206745cc8735034627dc327866716ce00740518159122e1af23cbc19d034627dc0cf8af30c8a18ec024804f11ae2e3a0b3c6450722059a39ac19d034627dc32283910952129c5cc8b8d02cf198498940c780b206740cf809d15e6170c0d189f706ca064c322839111e223a4314894f257e1f9c0638b99262630bc3308b67171a0b1447040c780b206740cf809d15e6170c1b2807b070e18ec06386db0f5e025c486868102ce05c20ffc38d070e0a0a0b3c19d033e2bcc1c38391189e239a063c19d034627dc0cf8af3070e18ec58b8b9d0f5e1bc45bf82c116a902760d1819f00b204344f580c7166e12a4123819d02ce14743e9809d0bde0d9403d8641071a064c1c3863b0f7a256c4ae89130d7a193c39987ad012e1704478855d188a07fc3a84733870e18ec53e41ff8db6255c4a9895d0326067c2e0879d11e20c542ab8b1f0de62cc2063c19d033e059c28e87d3013a068c02c810d13d6260c2f7836500f619141c881a12626193c3c987bd012e1e0c4ac895d12be17047418d2303fe31146178661018e2c220ffc1a3033e27ac0c982c90aba1cf44788797093a2b4c597823d0d462c6a0b3c09d0346067c02c810d13d6260c2f7807b0c820e340ce819302ce2cdc350869f0f26)) (q (ReplayFast.packedGroup 6 0x42c0a4806b02820d7c17688dd0f2e15740c480d1187624344a5833b01ee04dc079810b033a068c4fd87f1029201ac0a0835f00b219e4176818918760344486894f176a2e8c4a68913066a2df41998b87002a00745b681e90c9e19944b98908831304dc07987f102160524035814111ba1e5c2ae819d033e0ce428e833516fa0ccc5c381a313f60c3402c867903261a8448484a9031205c43498ba7009e1734102891702b22304478809f087211c43528ba8840b068c0ce89fb095218fa0c4c4a9009a080c42f818902b2243c05186bf002a007432781e916d901ae0d1819d026e03cc08589fb00b2067c3ec87d512122edc346868f174e01ac0278cd68293068c0ce813701e6042c4fd823d048e2df448486a10346067409b80f3021627ec123890900b2067c12081710d222e9c027868f01a21e0c03d884d1a7d05060ce813701e6042c4cc830d0fe2064c0cf83870c76050430986190aa2155c2ae855b17622eac3cb8ba3185a312c28e8ad316ae1d4c61186ef0f5505060ce813701e6042c4cc87f100b219e40cf814105760b241608b870f2e2e0c33d851d0286034461d8c23121a253c4a2931f029217cc5d8871b110e1ee448441498346067409b80f3021627ec0c988f109521eec48486ff110d050e32083870c7627543788bcd0f5505060d1819d026e03cc08589fb061a1fc402c86790c82064c0cf864511222b4c96f837710ba22fc4898951150a2ed45d181410286052444a8c3b0b9a17240f780f717561a3400a83ad1212102c3278824829304dc079810b033a068c4fd830d00b219e430886bb12120524068879f00f61a7c3508aa1175105260d1819d026e03cc08589fb061a016433c819f0d1e1a340b88ba7009a30141024143832603cc18692df0282224448987f30346067409b810b13f6016433c819f013e0134027817103de1a4431f89088283068c0ce813701e6042c4fd830d00b219e40cf84a3095207bc484869102e201343ad40f3826e01641c681a3033a064c0cf837f034226dc5cb8ab3140a050413e83190f2e1f5c2ae8313178a203428e83450bf6052463980f318ce1a8c60d8a67047a01bc4488c2910ca1e5410d81ab055903ce0c98137033a2e5c0d18a0503422acc18c87970fae157413e8141033e016418989b7178a203428e8345029231cc2fd80f30cf2127403881430482300434780d10b9e23c44a787a08287224444a87f30286027a189c1a115660c643cb855d0fae09f40a081a3140a06745cb89b7026e064c0cf83870c760c4c63985f7029231dc1a287ab06cf1dcc28e4313833a2e5c09b819f0c720c643cb87d704fa03cc0a081a3140a016433c8193033e0c4c56985bb12a230040268d3b00d61a3406885cf0f410c4e0d08ab306321e5c2ae87d701e605040d18a05033a2e5c09b80590cf2064c0cf8241047a300460d83130d221a840688c630a3a173c3d084a30bf6498218cc27d01e605040d18a0503422acc09b80590cf219041c68193189a0c6467087510c9e209463981290cc22f54019801d1a110c6609b8c4d04fa03cc0a081a3140a0684559819d172e26dc02c86790326067c5e2880d0a3a1f4c18c8c73048e052456986190aae254463487a10dde31da18cc9b711ed09f60798141034628140d08ab3033a2e5c4db813700b219e40c9819f06e20aec16482c10f2a1e5c613867b0a3a17ec13e86f10de6034463485cf0aae1e8418c894f009a013c4788c0103de12a43488c7284fb068455982c90f2e0aec3ca89b70c821f42079c1a1156626dc32086db01e60aec16487950fa21e5a079c1a3140a20c46008241028206845598137032603cc31086190aba22bc3cb8833189a0dda079c3870c761b6c13e8c770f56068c50288311802068455989b7026e19040ce819f1272317c07985cd0b9207bc63483ad253a13fa079c1a3140a06845598831180224e462f804d04821b6c0a0819d172e04dc3208193115e29dc4178833003a0cec5ea80f30ece058c3cb87d706ed09f61b3827d0f2d0d9e36d81a3140a20c4600824106ce31cc3ea814103422acc09b8641071a064c3a88c4d025219845ea8c5f058a2ed41bb427d8db60e341c3827c90631b6c0d18a050c820e341c3831301a216ec121824717aa31cc094879704fb1b7c13e45bb862603440d18a05033a2e5c02c836718e61a4463184a3009e16ec3f9809f00de01c45a045bb8346281402c831301a20d9c639869118c6013c0d08ab310622a9213ec27d184d0d9e2e787d50282068c50281a1156606745cb89b7026e016433c8641071a064c0cf85f709521e5c3a88c4d0c9e25cc48b89191226056456988d705762f543ca87670cf6317c28e855b0bf623b2189c1410346281402c868f0d2631cc631804f0b9a0c4c418814c8627068c50284a9048e016433c85ba828304dc02c836706d20c5c0a08313063630046138c770d1e31cc54b81a3140a12a40d08ab300b219e432080a3153a05642ab855d122e31a43cb86bf0c9e2f8254bc1a3140a068400b8ab294971e842519260904b091c25488249293067c0d189ed166a04dc02c8241048e2c4c347890892471a3461048d9895225244b948bd8946013c47488bd0871026e0ce819f026e01645e2896f09e204344c9880d0a3a17b43e981a313ee170c1b286db03261bbc3788b9301362dfa278c13712de) (q (ReplayFast.packedGroup 6 0x26c04b831b0b86016433c87a1129e013c0ce8993034228d40d189f70c820e345da8b8d0cce0342027c06b026e00cc086819d021e2e6c4c98059033e2d9c0278bc5101a026c28e8c211b19013e09b806b0066043c0d0819d021a28d40d189f7003a090c5cd899300b219e4320838d033e1d343a88071011e028c026804f02e22e3c349864d012e1c4438a87130da601ec06280eb1b51023e0ce81a313ee0e34320875100e2193c0d08a35003a090c31d880502b20cec454891712361afc5c98b990cc22e342ad882080e312a42538b990cc22e32019c06b026e016433c8641071a068c0cf808f09e21d44038810b06ca27ac07880330952129c59b8661165500ce0d1819f13d62c2400e824300660282078c1a3033e27ac584801d058a0674579838d0c821d44327867902c21b0459b8973122e2a14078414185062c7a019c1a3033e27ac584801d0486067457985ef071a19043a8864f032618ec0d0880502b2220445489170d7e2cdc3308033165633542ad83e70c520e842de85091661042e1c6864100d613c43a8864f026e01640ce819f02222ba408586c11601042e0ce81a1033e04dc03581111422068c4f4801d04860b1402c8679095225cc48b891902b2179c051800f03a101c609b806b011e0e3432084f10ea2193c02c867900e21d9c0a081a3033e0d944f58b3702162caa0a0c38d0c8201ac27887510c9e04dc02c8679034606740cf81a1022227a45088b0115ea042e12384a912e6156c00f891702b22224051801107cd023e0ce819f188a0444581407180d619041c6819f00e22ce4278812880e301ac09b8641071a06740cf8111160625bc094406b826e19041c681a3033e01ac4c68b3513da01c41218247161a242404787970252198c068ca670e9d023e0358071026e067c59a81a313da091c484808f04862c3411e8b1d06da067457f81a1144a0dfc2ae80d101ea02fc06088c7164903460358071129203440cf81a313da09045898059026e2cd412389090d222d0c2e584a306d20dd40ce8aff0cf2064c40b833b12a623ac3cf85f902162d1a082c16102d229ec07a408f833e068c4f68243161a0684512838d0722005400f8b3f0cca07aa038c19f00d62cd409b807105c63592038c19d033e04dc035808f02822bfc0d189ed00de2c740388b470d4a14743e9814302d2058459a833703422894320838d032605240b28797020a222c46a931f06761eec07a86ff0aae1d343778b4882cb157416487f48293067c03581a313da068400b8a248287067c0d1806b13da067457f8141026e05840478b35066e0684512898d03260e1c31d875305ce1eac406851d0fa609d43cb855d0592235419d801701e905060478141033e01ac59a8137033a2bfc19b81a1144a068c4f6898d03260e1c31d81430ea60b9c3d5880d0a3a1f4c13a8797059222443f988fa8287067c03581a1144a068c4f68017011e05040cf806b166a067457f8337034627b402c8641071a064c0508159028605243cb874d020a27545e28b2119ce0c241bb4149833e068c03589ed0282067457f81a1144a0e341bf8547017e03041578b248287067c0d1806b13da05040508801263e056459a819d15fe0cdc0d08a25026e1bfc0a187970a8e03040618165164a2d343dd87230a39050e047819f00d62cd40ce8aff066e26340c9810502920ddc1848b210312050a0a4c19f00d6263409b819d0fa60d9c67341058342067c0358a25131a0aec1608b25164219ec0a1408f8282067c0358b35026e067457f8337034627b40a48611011e041428e81e903fe028440081ef263e130a0ffc1a1033e28940d1801713d907be0a4808f033e01ac59a80d1061e1f540ce8aff066e068451280590cf219041c68193100605644a983770f360b2436d874d0f2d07a6035819f033a2bfc0d189ed00e22d1c0378b1d026e041428e8149011e050459a80590cf21a8c2678f85121104160cf819d00d62bfc0d189ed03d22d1c082806f0d4a2c72082c06b033e07a45a380d10292171c5a4819d026e172c0f78611166a0c3c3ea814115fe0cdc0d08a25034627b44c6819318522c9433d8797059222441bb87f3107202840bb8015003e030c59f8b4d078e04120f4c19f00d603440a485c71692067409b85cb03de184459a830f0faa050457f8337034228940d189ed131a064c0388c29164a19ec3cb82c911221fcc46280a1013e005400f8049167e2a4c082840d077211d2047c0d1033a067c0358aff034627b459a898d026e18cc1bf87530eb21e34085851d168e1f3c0388a671a9a08bc0474149833e01ac59a80d1061e1f540a0819d15fe0cdc0d08a25034627b44c68137032605243ac851d02162d1c03885f9185207fc592867b0f2d042e3a9863306fe06740cf813701a201ac59a87590a3a1f3c37f898d02162c640c4c7110c9905260cf806b166a0c3c3ea8141033a2bfc19b81a1144a263409b80590cf219041c681930f3e25144a78951263e2b4c15d82c905822c943cb8b210cf614742fd87bb11e21bfc2ab85f50e9905060cf806b166a067457f8337034228940d189ed131a04dc02c86790c82064c312861b094612a424e81ef12122d1c348868d01a2049c085879f12a22b4c16282bb05922c3459287970cc61eda085c137033a067c3ac80f38d3e1472035c13700b219e40ce80f30fe2) (ReplayFast.packedGroup 6 0x2464026817106160904039861b0b8216fc5828af700f71a3435d8b0080e7254433c819d0326067c314879f003e2c12026c19f034606744f48193009a18a425184a915ee1a44580404d833a067c039404b806604dc035801d021e06740d0819f0222284416481a313d21f5c02c8193009a05c402580738b8216fc582869315ed012e09b819f033a01ac00e8111032600cc3eb810f034627a40d08a11059201340b8855d00b219e40258b0500e31a3c2be8b00809b0c2c1208ad2809700cc09b806b003a043c0ce81a1033e044450882c90aba068c4f487d700b219e40c9830f0f3e2b4c4a78247048223c4580817109461a4457b4017806604dc035801d021e06740d0819f02222844164855d034627a43eb80590cf2064c3b285ed0672005c58285c1061e1e7c4a7895111e22b4c25184a904822bdc580869102e1005e00e833900d617b43b28033026e043c0ce81a1033e044450882c9034627a43eb80590326005c2df8af70d1a1a4c5808171048e0c2c471401780b204dc035801d021e044400f83390bda1d94019819d0342067c50882c90aba068c4f487d7071a064c1bf88930c524c7c3f387bb0dfe1c0c578801701ea02fc157401f833e068c0ce89e9094612a457b868d16010076035819d033e04dc02c801d178a007c0868993101a14742f681a313ee170c01983650aba1f5c33c8193009622f42c68589103e39ba025c06b026e007c086819d033e016400e8bc51326203428e85ed034627dc2e1803306ca0b242ae87d7171e012c038869102e20c5c0268a7680e306740d189f703262e642548544809f03dc2799331102d012e0ce81a3002e27da00fc13700d60d940d1819f13d6005c0ce819f026e016400e8bc51306203428e806b15e617bc0d189eb0db600cc1b282c90aba1f5c33c8193003e012c59b804f06d2090458786910d1e2cb45258096809f067c0c98365034627ac0ce8af30bde012c59b834500f6128c03989231659012e12384a900f5007e09b8059003a2f1403585791b190076019813700d60d94164855d0fae01640d18193033e013c2f7810d13d6007459b82470952007c587804b00f617042df80970d262cb2025c19f00d604dc027810d034627ac00b8364803f01ac09b804f021a0d940478059026e01ac00f804f021a067c2df8b2d0b7a2cc40d189eb003a2cdc254824700660d94164855d0cf201c40b080f510361fcc02580a2811f067c0d1801713d501c60d1819f13d612a412386410c7602840ac891712e6194428483ad1655007e0d1819f00d604dc027810d13d6007459b84a9048e17bc0198365059215743eb81930c52220400b8105014100760d1819f00d604dc027810d13d617bc0198365059215743eb80590cf206740c9809b003a2c24038862911da23c444088bf129e03145878241003e2cb4346808f012e049c3ab88950a3a0d043508b1a818b026c0cf8679071a0e1c34780971216050200fc1a3033e27ac320864504820144051843b002a007c1d08b2b0cca102a047c09b0cf2067c348868d024e1e7c04b407180d604dc027810d033e068c4f5803306ca0b243eb8059033a128c24e8b2d165e1a44587869f048214741a2807100e5007602c813700d6043404d81a3033e27ac2f7803306ca0b242ae87d7033a064c04784a3093a2cb4597868d012e00743ab80f2803b04340cf81a313d6064c1b285ef0136023c2518b2d0d1a025c3488127003a090c33c80730f3e058c4a5833b01e9026e0cf85c10b7e025c3468b2c811f0074121807b820a18a444080a080e7068c0cf89eb0cf2064c30d84a3165a1a443468127012e2b4c4a8879e809f06740d189f7026e01640cf804f1882090411e817116f21a445c784a30d4201ca027c06b033a067c57985c3034627dc019813706ca0b243eb80590cf2064c027851d00e201cc25184a9093a2e3c5cc8b910d221a343518171012e2de418b879f06863712039c13700d606740cf851d00e217b457985c300660d942ae87d700b219e43208633071a064c1c3863b06fe0684478894f121a025c3d58bcd0f0e1b5c40380bf055e15040624071870e18ec3a987ab1841013e035819d033e2bcc2e181a313ee00cc09b8365059215743eb80590cf2064c02780710c9e1b0446c8b9880e306740d189f70c82064c322807117321a7c3c886a11722224c3148b7911861f9c18a807308f2238400a83b908122e32038c679032615f2027c19d026e01ac1b2803300b219e430a85830bd617a45c88b95009e1a7c5cc819d034627dc164855d0c82191419f863f122e24645da83150e762e32027c19d0c2a19e4327804f0d7e1b045cc404f833a16140cf8af30b86264c33c83870c76243c4a9890d012e1dcc3d5403380d604dc02c86790c820e340d1819d0326067c0d08033021a170c08789f7146a264c5cd804f00f61d9c3a88129171a193c0388b990ab61f644b98917176a23c415d85ed0f1e1e5203dc06b026e00cc086819d021e2e6c4c985c300b219e40cf86db178a203404d851d012e17b4610831b0f42251498f807b06c21ef203dc6db006604dc035810f021a06745cd809b012e0c6c2e180590cf21e844a68913128a4c7c0cf8bc51326203428e8c210bda013c0d189f70c820e3403d835f0f761bfc3a7864f0cc601c435f8b9880f71b6c019813700d6043c086819d1736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ee168875091ef0d2c0c648eda0c602e4805483f88de20fc4e948e791ce02ec05c90b091cf444405b90c291c309546dd48dd85fe07ea45ec22f1179236685e80b72215235e80680b920e1235680480b920a1231e68b90968ecf1d9c80448c58cea2aea461c7d90fae196a460c109017922f600081fb072a0b84953426988221322027c55704d2013a457c51914b522a682880bb203d17d608485f4912b033c08882649127198c8154891a11602e48084889a11602ec8134887a00e02e481e4881851e40ca430c3d50a89217e84c80b9202d211e05d903c8e431c841794805908e201405c9004908f042405d880490631624541882f89da1fea412c01b247920860088f42903719cc84a481780261e3a406c0111eb91d6e3f688730eb5202e170871c900f00447a246eb82c21baa402d013016e40a2401cf4501723cd2400c60d03191fd62338ab88fe7003c79e47f1801e3cfa3f3cf730fa3003c81b47bb8bc2055a3dcc013200d1ede2768a9e8f5b15145888a9e8f430554190879d865607e23cdc51909da310c2a247979e9e004483d47958b160bbc3c8c67312011e3e0088f38884f1c74117848f084d1e361478777909621c43ad477384aa4c4a3b3c0b7203d1d7679a80b71e6d1d6e00082e68e771f0411487e48e6f0a1441d471b8452007a38ac30d24ca17e2389c117104e21c2388c5670ad605b2381c01322c51bce14288348de3147c149880e80ef01dc42381b48ddf004c81a46eb8a3e033a374c01320651ad600990428cf70034760466b8b5a4b22333c01320b9198e05d90968cc319cc53746198ab6058430c433f8a2e0a440d9833f109517e60e185f88ca306f416681b88bcf179c964464384ae173231fd2b1193118e62ad80cf00ea06d2312c0a50055188605280628c3b02fc05e461b89da428a30cd2cf00f1185680580b72041184e80380b7203917e614781b28bef0a7c0de45f5817e4c1215dc0cb019e0aec07b45ef914a234c19b45ed8a52042a2f5d015016e40aa2f3c71d045e1f7c04845cd837206f416681ea8b970e8460945c385de19cc92d45c190e6250a2ddc00b1d8116e6009906e8b6f002c75f457d814a15f22c2c00b00263aea2c1c67517f915f60b68097812e00ba2bcc509005515be0058eba8aa300042a8455b8a320f122a8c0a5247a022c2a3c3550319151628c83c28a3b004c7e241ef83de3f12284d2ef020615bc01745078abe1402282c62b0c6a14fa27fc06300ce17841da44f184fe4c34320853e88b3116414044cd8bfe38da261c5310799129e96484230bfa174c2d9443f864e0c9421f8385064e0c94059806289471e2c33986e8893b36c423cd279098907561be838b03aa49ba23ac225037910fe03484b700c510e61a3827e848310fc1204437837a0c040dc410f886e10e4577810f170510e6088879c886f2c7c613810d16fd102e19083b488131ddc19187aa87e309fc14f83c687cf1f043bf43c783ae06ea1bbc2cf02050dd61ba8fd084eb00e413a421384522802108c213042209fa1bac2711f850db62c4841886d308a40dc4367890e4b24531842286cb0fc429383cc85b320dc91482d886c317442ec842486bf070c14b81b31b3a2f8a1aec2711b610d0e01d847d087e108a19fd2af25120cde1e2833588ce2f2496443338b4e1f8426692c88633142c62443178072049c13a8a8902150c561fa83cc86274c64066430d84e21d72185c53b07990bb628386350a090b9e141826485b3085c5f942c58b0e19dc9434299a4a60a0e0da82e1042e07ea13ec2850f621cb206dc46701b509d6105893c848f1464121c2ef0b1649ea120c4490501086e2d98016840b0bbc2c5928c83ff27bc96441ef80263efa0f4c207044207da0f3c67518fd079601d8c1683130fa44974171808e1ad20b4c915037905960cc893080d712ac0354051848e01420b1c4431711056601e8bae815f2f7405741498b9e2c5a0a1c1e7071607920a0c3fb173d04fe1678736826f247c41a412f807e2232094c19d025d049e36992c682171b4c405410584521aba07ac5cf11cd0186195806081e701045a540f186b22ac2068c2dd0c390316021813e81470b7432140a18bc628fa04fc5730a16138204dc007005a02dc04bc2d90205023e25880b080f7011c2124073865a176c3d640718d8219aa035c4ad076501661be838b05550146254809f086e18fa026c5b90c5616da025c223037900ce28f83c2803f0aa40de401d86461dd43d54017833a067c02c8679026e01ac00e810f0222005c28e804b003e184430a85eb15f200cc582830f0f3e2534489819f034606744f4869f0c7e2c02019c19d033e04dc00b851d00d60074088810f13021dcc1c3863b0065012e0ce819f021e04444c083870c761d4c14c8033901a1eaa00fc19d033e04dc00b851d006601ac00e810f03420444508855d034627a43eb80590cf2064c025835d066a2bb4026801f160a1e7c4a788f109521a84580401f80b200cc3eb813700d600740878111033a06840cf8a110aba012c1ae80170a3a0134039886106c2068c4f486790326007c476891300f62bdc028807102e10146028820280f7007c33c819d033e01ea026c19d033e26041c3863b0b8216f45828afb0ee61bac3d5404b833a067c09b803300d6007408781a1022228442ae81a313d21f5c02c86790096) (ReplayFast.packedGroup 6 0x1ade460801320720004584878d206621c41e7c22910760a141e74231854a08c40de40c9832a066406443e5894a0f9442b86b6962f0f442a24b13a04a02dc8074b118a2e131254bc51705222a5a579caf3161f004c8234b09a55e4a242a283a7153d036e06d84c895e71bbc584810915e52c2637489510b160bbc9488b09002600145339044961b1b345fb4b098b16004c35a92990cee19cc8208005207619340088f3907270e4c426816b0baa00721c9c20f07252c16366873f0de92bce0008213045207ec57981bc9417494449f826314161dba57ac22714022bd24a8c8c112a12bfe1498b5895eb207441a8af3868e0c12578c67715631624525ca4b250d297633b8e3d026e3ff2460c4bf1181292e1d4924692b3083417b81f8929f18dc3ee48c1829a1bba17ac14d05ea419a43ec94f03f1172e360866c8727112c34d414d8b9602fc460814d0725172e0a689ec85070a0c92f414d8026053226bc677181d053643e814d12b2292c28d828f000a1ddc94484c9098a172c41590470b0e135a525c14d2089256682284d70522184c0028c0f0cee411c4159043152620ba43ec87d0dd124f6107844b0d3121f600980011aba05a243dc2930a3629b243bc005105520ce3d186fa8edb121408946318eea1a6a308c42f1f0d16663668ab08a4b10bc7bd4431841e10c214dd18b0cee467a0a6c14d017e230414d444782c2045a14dc29b0727004c52543118b1232ac1b6429b86220a6a18ccf630cee3db2188c013000a1934369814d017e02f418c831100260cf6823867720750c6617a80012156360433b8367123d0a6e0a680bf017a004c14d8319062348fc2928d5d06210c6619e80050c9a004c369831908ce411c52e891e86330c64089433d8026001432686cd0b950c4600083110796044c96484230a6a0e4a188c47b090a0a04223859908490a6e17a9040829b004c443814d0c62001432686cd00260814233829b090e004c81d9043105e4b445b4414d840a004400980050c9a1b4c366814d0536042400280010622004c43b867721810a6e002864d0da6411a102c0130c25053637f8613208613b482382ef0b160814557893d04de09ac46688d310464ae4439811504ca0cf414d887d10f620cc4ac814d01ea1844961876c90ef0bbc2c58013002248bc92e925325324a1c4119251050e13a408a887704c52bb600292fc95a319dc2c39298959f1774280421b86fe18ec1c3830504352ae682d8677209d046e08d873885eb004c17a4ab3851e0a4c8e14ab18e7e07fc37b85db0a0110fe21f8278954b09c46e84aa18fda0a0a4add09d01724062432c95b10ca086254bc4c515274a243bb4a05a05e02dc80c42f5940a0bd24a1c4ed12852a2675880b71d6511e628d84791b692a0e25f88c094f70c1400b42f585ea19e400083a1206605a411483910c7619141c3819f034607dc22d8065042905a6114816894ef1b340ff4a6f85de09924afd2c302ee1fdc4af41ff8e7e1be2079c0f3091207fc5554311890e0d9c089864d094e18cc320831094c70994497c21705c210d2209c15109810bd650282f5125e40ec33a842d0826184a497d03b206a0a3c81a86751576494c3f682e1036a085c00081fa92031cfc39242f5920224bc17a919722a60034778896f95ca0fd40ed81b90d4619b2480c92f05ea25bc4808a63112524064b7892f05ea24044638a638002121c1b38ae5001a33fa4b7c96f125e292e423911092df298c4b749eb8b1a10624b7c92f05ea221c8cb916323160a3c216800d1de22b9418a84670926142c4f540738df201cc37b492f949624bc1d0903b1a8a25bc572492f85ea40fa379c49315c90bd649786f305ea298e33a903a925f0bd43398005125e4a740008d8d06cd24be33a8673253a425226bc0011aba0d9c81d42f589ae3774000836709ae458c4438847222224bc8a98649249a4acc002903b085a106420b858d1bde119c32692fd0796044c367919d07a2142c17a919a89af135c525c0050002121c964811309ab13543264a05800235741b344d7a07610b40028a4d08ce044c26b864c925f2aec3f6892e8de700046ee836688b31bcc1324395872a11623dac6fb0dea0b5c3da430b8616007c50286310c1a387251fc2ef24e5282e3c482670df505c6247822f02e20232502c6310616021c00f49f7853a0f1a4f6c013110d0c2e154853b13da0c2a1e7c1fb05c209921cac493045e0f3c06f839493db06ec50580ea929320dc4a4884c93d7105c7f788b302c2322a4eac29720d125be23381e692630c840aa445992de24c2228c45108b1264e2d6816a8e271c4c132409b813600ba4c6c5351307124408949738b5a10921f8c21d044a0fc2383c32d0f01190e0528064846b0f3c2498235106a2fe44b986430e0d25ce1e78493046a20d45fc8707004e0f2a4aac58912a9104e2c4841292df1c74117849302560e524a8c0132071253e0fb894985c22cf24a1c51b05262ef45f14927a512249a292c52507e60f324a0c161127b2b44263493985de2502173c84b10e20b9a498c00109261c741e7822f01220d2c5f5492f80020a6614782988bcf000424785e692471f7c1ca491f802640ea48dc525079920c633a8830922f18d431e845b0fb9245633a8c48921f162433a9248921b458c05c90ba9213004c8064831885a20c2480c1090c39)) (q (ReplayFast.packedGroup 6 0x14242f080d3000e1c1402b845c903b0b3c1cc8147076e0f440128029182214242f080d3000e015c400c04302ad1fe6195827f04a2094c01547d9833206546928a3088730b2c21c47d18f462f143c086010ba216c23dbc921245248cc28b829118b63642151c23305451eb601f8395000d0ba611682e88f3b1e743d3c7a70b12162c90247a7a41e16348fe479da25644a42c391268f3727fc35447898f12445c8888587221d1e266f7858d0b16462a3b4cc2b0a32461a39dc913110919f628d867d019d1b2e021879d02651ad68258dab20a119ae129805b04291966044880101190afe18482bf111518661c283b481071834041818a84b7096c05845f78da2137a2bfc34f049e09fa278c6c10d321a5419685db0f5513a62e8855f0bfa0a0222cc459028d13962c386770ed112a65e38139259111e618e827888b30edc4f784de867704cc301813a858f11141d942bb909621c453181b483b300fc0ec4289873a4a72079c04101e508f635a9076847700fc11d41e980221f420b2c03903d104de0228972825f011433541118086256207bc12f026d032e052802e819319cc88b407d81960b1c28c80c907aa21843d6879b1816226c44f88a109d21394088857f0b1223bc965881124a2004444a828505121164009800d00fa20d47f640c981960b1c06480f70022004c7bd918d115e23343f1890f0b2a4682065c2c70a320c4c1ce823d07aa21843d6879b1816226c44f88a109d21394088857f11de4b2c4089251002222540068289163201f42658f2a80fb302428c816100fa032c15d846b02ca0cec32c87d911d508f61ce80c906260044003803b1e8d01f628c81610c3201f4065823d02ca2a74254865888b30b1c28c80f707aa218460588a1102249440098881112903de07b82c7858e0e6c1898a9908b20b1c0098011019220847bd8589149619dc823839b25fa20ac82289431efd1166163831307a70e6c3fc42c787a625040098011019202fc18984bf22fe3dd42c48039000e11642ca873b058d0c0641a8bf9103a08ec1a3830088b3042405f804d152e46247f582ef02c226dc96b899887a72504009801122fe453c7ba828f129225548c142e9844209fa171c2590d950b1e114883b0372351c3f242c18dda1f9213bc7a30efd08ee113812f0bee1e220ffcabb24a61fb449781b481930034009801103fe03244a0823b1dde3a5c45788cd0fc6243c2ca8ef28477099c0ffc64f019203de374800d002614641478b09109621c40da81b304ca098411d82e3057e074442a884f150a4c3c13b87b70f36232c1e980f6819302fc18984bf03fe03240088013001a0b041cd8007194e00e474b42c1801a004c0648eed04cf076c1b441bb83b606ea064c1ff0192004c133839b002620ac822851b0526090c8234267817e0ac425f8543230e146c14989b1048620ac84440c983fe099c009800d09da193c822851b052611e426282e105d20b8c46588d3263248a44908873019e0334064826102c20b0422c870f0e1a32340d987d30476223c16344598e3a3f92133c313163a004c008839b000e00e47bf41ff817e116446481ff1062003450685891d7a1cfc25f81db037206ec0a283c1050a0a94127826702161e9c278483183fe232436984590022004c0068a3310621b4c32680030782461441788d310e63bb40ed8dd31eea06ec14282a504ca08445d24831a30620c48c241ff9192116452e872b03fe0a3c82641ff8da6162413387a3210610b433a8d93062222dc2719251197607fa133cb05112e138c133923694bb23243958013229e0a3c0098011119211648c28831105e234c439826505c24bf400181f91eea083c8c148c991920e6c18980070022004c52e80391f0529765788458919311640098af12311116622c872b08b2121c009917e8f132fe41138231120d129e0088f74890f0e7497e445988b242541ce8a672112121c57284a709da1e22253c4870212129a3c4c00d1e51129e25f8047164e118c253857308520f2426383d117ea23222e0c285048511664a08b1b0d9a28cc3668109097e0134177858b1c7a2c7c22c84e30b82193409b812914ba05844cc445985de2abc3c488d31ffa21cc22c4b1f8e7e1b3417780bf237e0a3c12182650a1621c4394872525121f2c55782ab09c60b2c0ff4b1ba0fa2c7c58d82ef155e234c439873704c92c7e58f84ed23820a3c121850b062a003478f4b1f85de2abc3c488d310e609941478ff109262b940068efc92830e744a04b1d8026461258dc4ed2121250618987f88f130bbc2c589408b831b340ff8b0504ce1e2413185c10edd2c661ce8a8095eb12240894a97807e2bd24a8c0111f05225e3668b4490af1e8c34d43cf8d8219a2189c3cf062608121e7c3cf0ddd1d6e3d18696879f1d6c4a888970a2e0f3c000891f0b121ba411481fb037a0b845ba475b912e0a444a88517079e215c0028a970eb613b44698a5b0d6f20ac84843cf800a215c4158951112e1adc28b80130002410c81984ed098a234c43983ce912f004c42b800525fd07660978227103a2fe40fb82ff03b2225a35bc51700020a443ad85ee8627004c35b903481ef03dc18943a783be0b7a088c51905260e9c5848c0b0a8a21c44508db5102204440674a7594ea1c32579d2c505e5294652880f691831cbc3374857802640d457980130c26) (q (ReplayFast.packedGroup 6 0x1f6472186fd1c09072e0cc8195148a28c433c86230c3e0dbc0e58a470fb2242c4b6873c839719e40cc8197032a2844313862306e60dbc2f1868f02b6290c92086bf0f56244436d8d96832306640ca8a45146219e4313861f06e60dbc00a819103a2213c42889531222242c4798a470d1e290a0c8c199032a29140cb8a1112d6194c521868f02421f6472186fd1bd104fe0cc8197032a2844190896b0c3e0dcc1b581a5040221744a6890b148e178c090815a80ef19e40cc8023032e06545088321033627641b9836f06d6064c142801500920294055805b106e0e0421c8a2d042e0b3451882031456216c0d288511a8601dc0e640858332008c0cb8195142204e419080850bc6028418183b4810b06640118197032a284409c8321148e064404286e7147102160118139032a06640cb8a110642066c4ec80850cd628b2042c429004604e40ca8199148e06440cb8a11033627644b581fd0d0a07dc0428463027e396a0c8c199032e06545088321033627640c980ab00ba016c1c08439147228b41668a310d0a28ac0d28de6827f34dc2178e2b076e04847214139804606540cc8139027e066c0118195033227640c981971422028c0fd8679109a07e401482d105960b345158195033228c452281971422188c30f836f0322291c3ec890b1296348c39e86530d42290a0c8c32b0bc6057209fc19b004606540cc89d90326065c50880a303f6093451a86270c460dcc1b78a49027e19e442681f900520cac16882cb059a29145188a2b032207c42f1868f0f56290c36d86530d7e072c39e41f1832a06641668a2b05a22914165819b13b2188c30f836f06d6291c3ec8759125a37b432b81c3146e382c501829d060106460cc8197032a28441958679146a187c1b583630ea6064452387831216300c4a2810915e506460cc8197032a284419586790c4e0dcc1b583630bc61a3c0ad8a430212194c35f873b05e504fe0cc8195004604e60cb8a11033627640fc8103865619aa051c34f260501860dc82aa80b3094c02bc24d03ed00a60fd81f9049a0cac13f4023859e008c1a8813f01ae18b40c882ab04760aba012c12b0e39008e4df82cf032e065400a80290ad6040c069870500ae008c012805913022bf46088ae90566001c01c80a300c207c412d8b010caa07cc09c8d6f0c5618dc1dd849715f1096e25e825a83e70c546be4139832a065c0c98d6f07762be425881390d51073e1dd8e44814700e40cb819515fa188c1298a59011e12dc25e83c915f22bdc58083bb0caa38ec697843307c901860cb819515fa188c57581f5049a02140588af9096e12f41dd8af71602195434183e480b3177402c80390156016c1c081f880b3055c0ae83210d95015e0cb819b032a258c4f480070bba010c01c81568053065c0cd819500ae00a44fc8afb132e009402c8061008600fc40e81ce80c30b3c00380d3020618d431e815702ba04841bc8385065607cc1558227016101660ca8029033627e40128ba100462dac4cb819715f60b3c01c805b000e2dcc97480d31702028c33781a5175a195c6f1402980ae016401c802909de0e7c00380590072015c01484ef05aa0b3c0cb819b032a034c081863500c2008c17889e908160ed419581f280c3040c31e86350146065c0ca850904f60184380841d16051c0631a80390816117e02d81f8883b065c0ca8c1115de2bdc37083a31c5d01860cb819500c2017c5818ae915de2bac37081a51bd100a61678399028e0094014850901a6001a02cc057059e016402182d509de051c1db802500522004069850885ab0e7c20e405980ae065c0cd81950f7613bc1cf881d13d23044011802515d2016415980d301462c0c32b866f1af901660cd8195032e20744f480230f760b3c41882d501a6040c31e80b1049a06e402c42d5873e015c4df845f09ba136c38286d51c9a0b5468c86010e0120c601182cf0c6a18dc08180b10a660df412681b9055920764df82cf02ae18d42eb810301a6136a3ddc147076e0f443dd8c10839f065c0cd8195039e18dc0ab89e915f612dc1d784ee839f073c0a384ef9aee35a42768d84839f065c0cd819513f22bec0588155870a055202bc81d00ae21540e7838506f20b3c0cd819506560c9c190832f09de1bec37e86d10d9a1b3c2b88e7503f20ab40ed8043007200fc02681570c6e02c44fa89f113f627cc0d28788839f015c40e81cf1062214c42a815d02aa178c02193070df521560cb819518222bec57b83a31ad1214e0e78197032a00e44298981000d214e167805710aa0e044294855840e02ac52b4853807220c40e7884d260e066c0ca86fb0bc602841da8007018a19ac4b14831859e09e2380c197032a2bf46088afb16062bdc58383a30e0238d20e7c2cf01a6028c13c80010df21b4436680bd05620abc11282fd03f5015e40e86db059e188c1b9836f032e065400a845f01a6040c05186350c7a015c011806118222ba458186570e7a24cc42981cf035620c413c86f90d9a0ac2418c3790555018602e86e702ae04442324057903a015c22f80d30002065c0cd819513d200bc03082f103ed117e0cb819b032a117c01c8007130201744b1445f8e0a065c0ca845f100212dc22e85e10bbe26041598a5904b61a5a400c197033606544b189e9000e17844004057859e066c0ca83d1004a00a42598c1112c6) (ReplayFast.packedGroup 6 0xdc97e821e825b07c40c8819f034620240e781f3025a06841c8864508ae064c989821b005606dc0f08633111a125c355421f8322067c0d181f1101218cc1c3863b06fe16d453d421b907607ca101c399153107ce0968191071a068c1c881a10056064c0f141f19aba003c68a401d803a1a5a0e7c1a3033e30720e6c0411551072e33b89e6833b08a40fb4199987a36420cbc6750621064e0d181a107fe00b20c5c28f10f9057633a8a6482b708bc9204157838606a20aac2b903690096450892517c5005e6b2802501720e7c00381550086005c1cf838706fe4a741824155804a0e7c05c81a1033a1354073413988860eca012c0250272001405b92fd039504e60e78025033a068407282a901ce0a142858d61032e04b6675800b1ab9009601281cf07721904319819d0c76068429e821b01d60a141018001016e140c0aa84671af20c4c0ab8e871c62145c0a383d1077e2284928928304ca04b409c41578c761904281863302ae09941708d6b002e4c741db415790d220f411481b903ee06fc0fe815682ab073c1dc821b040602dc0e5815d02aa005c32687790209055e58a8d5c82ab073c1dc81a1033a1904319853d01d6080c05b8001050a18ec2b985b10846055c17081f902aa056c6b5415784ca21c49448d790273132428b8d88804b073c1dc8025016e080c01286cd016e04e40e68bf7031504e601280b7027206640ab4139833a068405b80e501ce142c142820103e504361cc92fc813b0e64533402583e2072c0e783b910ee080c0e58487033a06840e5887701ca039c39182a90c8a19040e783b9043e10143678633033e18ec2d8882b0efe000c3d18ab5032604e401289b9130a26ec086809c843f072c43b819d03420394154819d0342072c43b80e5050a1cfc36781cf0772190431986450c762fdc2d8801705c2064c203866f037e09944359229036635820c9c6330c7616c400b82e103420674073850b01ca0a140e78199032e064c93d421b8c8218cc1c6819d06fe068429e82ad01d5055e0ab8cfe84071904319819d034214f4073420180064bf20f9c19d033e04cc451813483e32f7c0e541cf839e35c20e8c3ed028d073e0d181a11aba004c6b581e1001633aa0e6c043039718cc10d4199833a068407280e7050a0aa4285853b1bfa39040cbc1a3034200ac01681bf07a220b209cc1970272387a0cbc1391c4e0f7467b41939bf237f42c48dac832305546b5418b8c6606740cf863b026a04cc18185ae82bb1904319819d03420e6c002839f01ca039c154853c82b70e1c1c88a0e82af002c6ee41558026357209fc6d307cd04e61ef8d0307ae391a096c57305c2005a090d289249a273a08ec5d90a050466302854081bb1774205408f80820242042c56b06ed020e1db840480ef157c2ed828080b30d44074818a805323a44728590804b265400340238332066c0ca8023004a011c0218039007e00a402c89d900ee05540474077832a06640cd89d904b6290c51d80771cce18dc25b815b14720cac1978a2d0d3a1a0c6a48e5b08de0f2c7244077832a06640cd89d904b6290c0138a0315c20e145168c0302b629042f085e314721a7420786831cb501660148025007e00e40218351031e18ac0ab4029804a00fc01c8043004606640cb819b032a28444eb835110fe063c12d862f0c1a02c412686ac804b00940cb8199004600a44b48006804b01dc084802900b2008c1b583630c2e06640cb812b01ba04b450d8a25004a03c4514876505e6220c4ab87bc80ef065c0cc819b004600a44eb896900ee01641a8862706e60d8c30b8119010a037404192ed031a288403680810c0628545128b2712f6086450f8867081e22b423b4119814a04e2042c059032e0664011802912d204e40cb819912d20aca014c119010a01640118193023a24c4014411d80b20464042835100460664052805d031e04e4301860d073a0e644bb897d12f2103c71080131ba9046604280590046064c08e845f00530d440fd824d0102280c01882cd0051021602c80230332066c4b08085024204641594121804606640cd805912c20d44042800701ba0634306822f01190216011805906a202140cc819b12c21454976811d03f1021602c83510046064c01582cd0ff101de011805906a201dc42681fb03f20834124819304fe0b3416880850056020452c863702b902161248199032e066c4eb80811406021203bc05900ee083c090811d0f41048602c835100ee08340f6802306e60d8c30b8199032e25a450a8121027201b400380dd031a0c143078753145221943de4121832e066402c802312d235b2042c1970332289c5098a1d0cae038c12d808f144619c451083c9039d01de02c8351004606640cb81f700ee0214040812112d235b409cc3510a2a4bb2090c08106a204741c092ed031e0b4416680dd0c5e2fa40388abd000d021633c80230c3e0dcc1b7836b0332065c0c9819b002a275c4ee811d06420e0421c82d1059a277c4f189db034a080442d885d10a225340e8890b0ca627944f085e30d1a295c0ad40778332065c0cd824d043e275c08e818f0c56102a02cc0230332066c0ca89d90272021402c80770cf206640118197032a2844190819b13b225ac0c9838108720b441668a31148a28ac09f8a2d03da28bc0c881cb0cae194c0e18a371486280c347812117f2)))) (q (q (ReplayFast.packedGroup 6 0xb5c12d805d00c21e041a983178e320aba030c31d068e0ccc2c8806084b71e8c36780ed01ce15c412d87810d860c5a12dc7190d8239d2126c563049a09dc38b8a52849b174c2fe81ce80bb1b7436787a30dea0b5c42b8697105601741b1825a80bb0e7c3d186cf087e01743c0824d0bfe1b0c10d424d80060244045824d0999017625a839d0732174c22e839f000a000c34f86010ef6022c2d8805d026510fe0018277178a1a7c18e834d0122022c12681ba86c70e7c1cd85430ac6303438b827684b71e8c34b83630d821e8c34b86cf0dea1b7416b825b0dc61b2c0de86a10f01096e36787a30dea215c34b84b510560e6c1cc847904b610fa371c7a30dc61a5a23cc56d0809096e017803104b615c4180443f90560e64001839d10ae1e8c34b84b50d9e1bd436e82d708f2174c21f845c88f31e8c36786f50dba0b5c23c8bc486c71e8c36786f50dba0b5c1b1862d0f861cb43a743638f461a5c36786f50dba0b5c364877f04ee2f143e383628ce319c428c851b0ed21d2600991f88ce319c428b8c2b00264382338ced3001a43a226ec50b0d9e21dc26e88570f461a5c25a86f50dba0b5c30081cf0e9215c42b686e30062051c33845ff8ba617fc98e477f8c0211e43c04597863a1b0c0dd447b8bfe165c23d81ce89bf137c2d0c5a1039d0a7e152829f03751d6622181390ace0eda3a6cf4b04e23ce239ec53707991cee17f81ba8dd31ba4825419f845e00fc0fb819f011919a601a80a50cb1095612a81448ad30fb4334856903a11cd60d0877d0e390e1e1f683868a8f022c2a3808c8e470e7c5394701873e107a0e4c1c10392414a373d00f0dce4062075c0eb01d202dc0c746fd837a078a373c5172025061e0018495030e08dc048433b800a000c19d43418fa64cba18dc34106351b8e12c81e2881f102c805403394aa00ca1d1cec3081e3ad215fc49f0b8a0e8a122c7d311c5052e3e98339048a0afa0a4c14902951b86317863d0a7d1b7e21e81ce8dbb1b3c41942778d9e09da2fbc4f90bed058e0b18041057211fc35946cb809606f458584cc89bf138426f86bf8a561ab627b81ce8d4f01943ed8066897712b425d808a8d4714a429c81ce8d3b11fc2114387879a0f2c1c3853682330f3408c83ca86ef19dc1bb427f807609fa1f8c49107e11a6633b846f06ed0ec628b8be5078a4a0437083b08d1b0a4c0b0868597c6033c40a8928846708cc3f2835303791a0e15481268d03293c05984b70d3119f656087f50ec519ee33d8011001a3a4233dcebb00123cfa338c67b20e1186e30d91f68cdb11bc55383b68cd718f499441dba55e4934545405583b6015232bc2930cf9195602089468ca714bc27084dd02262f4c2ff85d1155a073a18bc31d062d19162ff84ab039d0a06125838b06fa0a0229bc60500310bce18a8ca1057a2b942af85d90c0a0e1c0e740b187da14bc1e6408580760bca03fc537090a0f2202ac1b907320ffc6508a07010a00bc25b800700fe0154058464188ae281a31dc837127a1a8c68246338b52111421e8441008a13d40e786270c1a2472313c13d026a0c84373461f8e6248c230bc04705e5178e018802b097610122e7c46f07790b0611482c1107516d61268a94831b0d640c6459184b20b340dd457f8f821aa218dc5fb00ea257a0a5c5cf0636052a058c24d01611556182834903ed0d5e1ab87ce8a8315840e7453d873e0e7430085ae8a770014306860501cd1456336866904960b6c0dd45098a12269436f89c68a131b8c36e89aa89fb0c141a488368747154c1d18a1887f70fec0a343f78aaa0fda277c0d7031b183c0c6419f896e067a274c03511f20cac03244d58ae20b743a644cd863a0d240dd44bda4a24a0c49f8263098e1b8c3b744a9808605a2240c6c10d4d11de3598bdb03e204e222fc4f5039d116609792410b5a0c0c39a427f888a09fa228c2970a3e0332043c03f030605e404381fb14020c120bac95d107205d221cc2912175107686b851721b5106681981c7207d103e0e18eb688170a3c1489018880f181430386ae87ef1b84161873887bf0f7c86443f18902073a1f3c457076d0f960058ee487bf004c874405980b2063a1eed0430f1641021ebcc1320790efe2cb84248777428c13890648757004c3ce4397a0ce09c48534391863e04ea0a4ca9102910e3e0bc80e6871b0f3c55f850e87130bdc36541998a2e21ac4389233251206620ebc1d303ae06ea1c3c4ab07ee0eca1bfc4dd099a13821bbc58724890dbe0f3919886d711bc0e54017802e13721b3c4ad09722d7a1b1c31d0375005e00b845885d3005c1744077802e01da199c0170afd0cbe00b84a8862f005c21c4301802e11420b4c01702d10bee00b83f085e7005c1994241802e0902178c017062d0b5600b83668423005c10842b9802e13f20f2c01703c90ade00b8a9a853b005c56f422b802e08aa140c017120d062600b818884ff005c5354123802e048a00cc017003108ee00b83aa843f005c1cb421b802e0bea0f9c017071d07c600b838883c3005c15b41cf802e0a020ddc01704fd06de1f4843d0765068e00b8041079213a496440d399321ecc64640858376346c069808483430104340419f80be2f720b1c04102c5015e0588a5900ad064e07382cf020d06461f784c2825b161c20c401783220e6400b838d06fe07c410d82af025a) (ReplayFast.packedGroup 6 0x1276138849c8f7b0a443de84648f8f0a4433a88fc8f8706fc2e547758d821de43ba8bc10d7918c6107863110991ef69288c60838307041488acc8f77070456647a1845212bc39081b9043a07aa384c6bd0b3a143a29ac0e514c203a2297c51908ae311a00cc3ef0031047601880fb023900661e68c8f0a6a0062295cc5d1b21148e10681f4887f1e846628657087e044a0d1c52f0a56148c27c81a3016a073a329c6d50ca515ae1e784810e5e1c22232c67524b90fe61fe83f888c315ac2b3802c865f1b5c232846109f213d41978d1e8e4b3ce47a38f3d1e761c547a54097812e00b22a0c291051e43ea071c0e301e303c4392440f8bfa15020c0c1810115102e20589d5081d1ed60058ee68f670a3c3b6411b8fae09c4136811a8edb49a40d946a79fc611bc89b46898b0e163488d405980b2039a2cec60b0b39034e28d800124664c6491483c508ce034a304c4bd24b9137e39288fb0e59064e29880b9032504060838101059e137a23ec03b0d4d1086210847d0c1119c6177826288ff11fc33845a186c22d82281c76b10de1a2226fc0b9119d118e01d847686ff18ac316850280f7118c0f8807a80c313dc35f806109be0dfc1e443e98b2e0edc27a84f707660fa43b681ce8327064c07643ad81761ecc25983ad07d6168426d445f8bb2117a3d9c5d30bb2136a3d2c7df164d14062b385008f4313e436884d88f3f12cc2024627888a011405d86268d5b157c35645978a56148c36f859707d20eca2cbc52b0a461b7c35f83b683471b443da85df198903ce27b8596816b0fa40a3407f836e010432a8489155603cc0d185fd0b5a0f8403f8c9501690fe61fc81ce8a8f0fb467640b58a8e02d46fb837d1a651b7e22086de88f7118c23d807a8d3b010434e40298b7a00a2293caab0ba6195203fc48900fe10f41e48527039d14b627c802288a7114c67444e18dae073c10f852d09c11e6e078838e87a7146441f42d585aa0f4a332c00f00123ad22cec71f14e10b8e33282e289bb167426e47999e6a003c8034785a066003c79d4783852e48ec6ce870e871b0e34174874503be01c21c6c6bd0f921f2c55f838d03760b6c2e54235846a11361f6844c89d3029427441638082110c3ac8bdb076e2d740b185028c3f187c6ac8bd8823b051c08e83b28b6701040e681a1091e174c5608091030a16ca3bfc29105751dee28b89d2814f06ec115803f014e1962012c2970a3e009462b476980263cfa3b1c67715751d7e0b781ba8e9f142c3b147218dda29e4089471988de22d238bc5170bdd1bd60b086e38a32033a36ec39b150d1b2e105803903f11a4e02f8d5e865b0cb43498c148d87158429f425786fa095a350c44b0399075e0eb81b889970e74265469f93fe4c4a340c73124850d860009297058e0f841b085670ce312340e744d1a52e1114268807a85ab000416a465787d6148c1e64645851e0a4c8ac4633888a0732304c48b039d095e12b86588c07002c0078e9a8c030fac48d45ff8aca05b22fdc5fb23da16348f145fb8b12162c8f445c9837a19442e6837d055d171e398851b052629d4652459788aa0eba2a4d09b017640b21e3c1bd00960f1c13a85488aab0a442aa459382c2195a2c8d27d0bf115c6148927315422aea2b6c291038615569318c608a9308940dd453788520c42277c55503f113762c981ce899b1cc492a8be289771d7c390879e896f00d40fd8275045512be5e183ef191e14dc1e544ab8fa2008a06ac67701a9068e24481a2894302fc3b442f182ca0bc21a2c0bb0c6505de1a2817689271b34480447986a213ba22ec0050c99087610e879a889b124c1e5443f8ba61912204c5d5081104a607b8128883b1cfc36686f5065229da20cc7290c0e1c9a1b8c21d02dd096e000809101160dc412d8df6874700041178090871f1cb439385050dc218242b181ce86e3000425d8e0e86c700040b441eb83d6050c16681bc86b309e437c417582ea133a199c4af0d5d05de2fd8176862f12ac35540eb81d6477444c915e860f45ac00991d285af123c0974277a3be14648f5425b896e0eca126d181002647d20e4c749230d05268ce81318026483208fc291052e107207fd0ff0522436a075d03904e24212040c3f9089a0eca030c21f197d01761d181c90831008e3d186cf0dea1b7416b8bd10d9e1e8c37a86dd05ae19e436d875310ae1a5c25a882b073a000c1cd8399000a0e7c126805d00c2020434f860f06b204c43c287a508ba073c2d880490a9215c42b68109071e047c07580630d861a040dd801500460c1c12d8149137a27244e189cb12fe12842e485f109360dc407f425b9312263c4c58985130e1f542e387990be2126c930413180ba215c415839d073e02041ac87a30d2e1b3c37a86dd05ae165a040c7a30d9e1e0413b85d30c0604c42d8406180ba1e8c36780610f021f7c13b406180ba20ac00187a30d2e1b3c37a86dd05ae1a7c0c680f100c2086c1278d6280c301740c681090d9e1e8c37a88570d2e12d4415839b073e09341cc839d0db61d4c3c287a5023e11740248061139605244c540618dba017436787a30dea03c442b8697096a20ac1ce83990f4a11740c68785023e018455b8081037a183c0e780a50e820e6c33884dc80c30b5c3d186cf00c20d4418b878080bb1b3c3d186f510ae1a5c25a882b07360e7c12680050dba)) (q (ReplayFast.packedGroup 6 0x4bf4852432f8552108400783e50fe613dc7a385150bf2212c957832f1e891456401870489ef011c1ce92fd1e8e070c19f8f4c865f011c19743e5801e0e7497e84f70a2a002c2938fb707ca3a8a293c04705220aec957832f1e8914567c983e50c0513de007839d25fa3cf47a684e18efe1336957928907e50cbe2d386d70fc20cbc15a44bba5fa3cca21fc00f1e55108600987f087f3234c45283f38a562c421f2c6d7140e0cbc65043d38dae0cbe21e85d90886169c1e98001065d0f4e2d385f714121ab43038d1e878f138c65043a3852e1baa154c2d505510e36007800b1d210a06016802f01fa0a040f14173891218b426583f302e501fe32a85a30a4e1224555807f03120f221b0c013001e3e72154c00f00260aa47a0839d247241b418cc4450d3a0d82154c01305520a32187c4450f260efc2d182af87f20b1a154d06d054b11141f0879303e20eca0e0c39d03810a360078f408477008c7d440a7814e08ac46e4231890a168c593417382e61542113c00f1f3507ae0058f0883b3003c7a241c18e6a19320dcc4f70841048e01f822f03ed02a628b87b7052210fc3b640a382be0e8a025c0b909c1009e27c8c94803f409c0e087c90732012c11d80a9051a07ac80e802704520d8c00f80a3024606e441d800703a600e414f81d9045220ec1cc82270fca1c7c3264227850a08a496a820d0e3e07d408282e10646119c132869b117221c2091d027024619dc3da40a39fbe44948599119223619dc34483d2804f08c45fc80a3106a089c01f82a9004d07ae054823b00961f240e0822906d220ec15284af03d60e14128830503e90a361c6823a84af0d8c329423b80961f240e09027047603dc3e986491f7a076c812423b83821f2402580a9044907660078318837b13340df8368815340740de80a90f92070402a804b204e4b540ec87d50475075611481d5107619441578379068e07ec4da81f484774acc91792330fc619ac545883281530e1c3e4402784ae19642e68027014a02a41d98d7b028d08963d0883a83b308a4384883a837b03dc0e04123a04e20cc335846f00163b7444e8ecc80971f2408687db203a1f240e092a1204e14540ec8bdf205a012c33a87c3037a048c8a385950e5d048e07b82710246003c112846f0ef634a41d8889b114215d414688f524a21b94131830f0975089689785951ec106f689c85950475048e7f085951061012e813851517be03dc8168271009606f485b913d024644ca0decdd1001e002c14282931ea20f1c759404ba05e14545ef80f7205a09c495992330f7a27dc6e8800f050a06f40258225037609d47b28f2d0ef63d820ecc05503b20f9433a800f00163a542ca8ee087cb01541f280551066192435381db225920ce0058ea88a2b2f7c95091192246448488d85170a2a447439880f710763f7c142846f17c9172611484af0b911f0e89f92d5093a1f0a418c00f1e591f6e3e487db2039145602a8514905b1b0434b454795ba19220d1c54703451a9e0058c331db5048e353889c8147089c01f88351402028c091447585f2075a1e0c377180e492a1b8c6d30c9a000c4ba8371078206ec14f847485c70b041b4883b04520f3417187210d5120763688a328cdf19bc94348098b0e0b14337c4e3249e0eda090c587024113ee0a384fb0af919ae0058eda871b1b5496a87c883830e343e481c1204e043440090308a2b002c76c438d8f92070481486d525a908869418c9d1415026600189750da628cc3e086c109021af4117822d044219ac28a838d013113560ef802a84d3004c81141c1a03e40bc0e087c9203a135481388090cde09a433b8c33204909a6892913522860a4428b87b703861db44658269256519be81384af00163b7c773866f1db120264049031105a145c40e482d8cee2b5a40ec00b0f8e3b6a404c2f30f79200606a8c5105891f6e25787bc8f8f1f6c65047bd80163aca26ad01d03821f2426a90270fa64acc9149021052206cc0e1902a8cdf19dc56444d58f7a409c26a83ff0f8d135681887630fda1f1c8108291036606fc33784d500611fe60df88c08f7b1ef481447c78f6a3acc33b87bb052240822b4cb7724fe15a466847bd8732207a0e0d02f038240743e4902717be1ef43e4901d03822f7c96a849d0f86070c40e855510111f0e0078f668f7b1f0c3de81c30aaa40823ded13f0f7a44723e1d141228a1f1c89041c1838240ba397c00f1ed5127622b863083831f2480e90270ff21cbc3e18bdf038232842718801093a19d4232925106ba30cc88c449da25e447c28b849c900344c48a2851712291f0e17981c197be07040058ee10f7a3b620e0d1451dc6448433a81c08e5f12fc1cc882b0f861cbc1ff8ca10c82138c4008291103a155413881bf14da21ec08e8517216920760078f6890031904404459f8b96167c1e7472f80163b8c76c835d052221ac91489210e5d1f0e17983ed1002002c76c87c30aa920260078f5e9003002c77147f9a04e334c0058edd0ff244e45ef913b08ca49441ae911a8ff30ffc2bd823b801e3d9205ac0b5047510fe46582688347068c21f47f58f8636f23e4c7c920451f7e677871c8fb7138c16247d98cee145c56b47d7885a36523eac6770cea45223e9c67720611f4617081fd03e91cbe0da81b3042e06fc35e80710f621cbc38547c980264072208c41111a1) (q (ReplayFast.packedGroup 6 0xa442aa84c7159a138c33a9083129208ea2a8c00f000a4bf47a390a50522252429bc2892141108e005801320be108c82e452fa5fa489225ad06108cb001484692fd0386424c43b85552121065e31f923a80974a84054803b0096065c25a8fcb08ca145622c800525fa3f4a232c00508ca4bf47fb44658b12145c6948a5b08ce232c941923312420f0c1e8856b08ca3fd225ac1971f91114e0cc8db0832f0424007819708a612d430e8005100620ac97e909b12b609c414889491ba2143633a885e896b114c237800503e723b40b081f325fa47aa229c46f0016003c00980050b1234a41f692fd10da11267648f4d0c8242a21f6c0050a290c3e0028269a5fa41a20cbd08b00260014830906f10564bf4042d091212606641ae404b8096004c0058ea71f8e0bcc7e2404b801602a401d804b002600140cb8387061e021478888d7062a0584147850b019e20ac98c920b10d60c32042c387000a15bc2c4800f062a09a42858675099228cc97e82d7242602147d1430f801e3c0c8e58f8d15ca0c54233850b146602142c191ce832f003c0cb906d061e112478d430f800a3af497e830e832f3c148e391d91f1e281c65086410852138c0cb91da8097012c1c3907c816b4bf490d404ba0de0c4c90b814d23c5005e36b808108a6005c27a804a81633eec7e185f91f99018636b80b107da02d427c84f50ad2018425a8cce86671f04199857e89c31fb4439812e89b33cfc140906c86231e64140900e83e7147c14b880e81534a840f98fcb03e602a418844598a2e0b5c52d431180163a9a054c45903e6003c009803b09b214741cc8fc90b120c4454c80a889773f3c2978fba81530e646888f311a26070c05482bf0aaa12ea054c0a909750c462c48399001e281c650842909c64bf418884c70cea0b5c7998641200513660f9800f1e560a047e3449385e60434187445983e63f0a15fd247248a4acc943849908da48cc2e282bf0786143450c41f383e6003c22c8c36890f0584378445987322a647a2444985e641fa168c73f092628f439342838026003c7cd829112920a2490441f380760a0c16881f308de1624694810d0732003c00380391e9907ce141803b05a2003c0f94441a1ee15b487c41f3873200ec0f9800687a700ec83042d1801e004c2dc846f0b1232b4694850b20f2042c09382d11e7e09d401c82f105d2237219fc46f10f10a0e141833f07360f4c5ef8441089212bc22c92fd08f7002c764445987362a64005800f1d3e15b4750444997be162400592d5199e0bcc0e886d30852138c2b48311098e1b0433a82d71e4911060058423895e3ae21e9c00f00260e6c00380391e7d0ec61408fa2867f32a4197c399001e2a647a0432d85d223740dd430f8b12003c5038ca10852138c18884c70cea0b5c7d5864124410b5e4698873119648a46de81a71b610aa63e086d30e661e042ea87ae851319d44224283801e004c01d828307320a245ef92fd05510aee7c88faf1f621c547ac42a98732003c00380391f223ecc7d7856d1f610a261c3839915323e9a141d1f31f320a0601c92f684d30fd45ff41f380723d0a04cc6d3013219320b9c6750fad05c610381ba825f0a4414140858eea2132035c4e30a6d00ee144803a80af1b5c2d380010fc24b241e9844109b207cc0a3403b80ae40f401d82d700760aa401d806b00ae004c894800f0c663d9201dc12f065e021403580bb00761f842228268825f015c035832f025e04dc2228c36825f004c152912880af015c0b88137089216b44c9812f04ea0c0c92086a514f905c60b8901d00ae05cc319828083e307c4163428180ae0a940b9c17104d1015e0b9817109c2015c8848337090e4452118c519051e17bc15d88150fda4abc31c407f8626236202bc4e102e20c3c02b807f02e6443202bc173035605c4270830f008e44347ae81b70462015c00482811dad0c3e0b9817109c2203488542af85220ec20b9c137248205cc0624241801e3e3a0b9c32d08b105c6084830f02e205cc25f839d017a48e20b9c06b061e11ec0b88241055e05cc020839d000e351418980fb0c4a06fc19f842282e704240b98d44855f0c3c3198170839b123c0cf81cc82e70e7491c8173062645ba0b8c2af097e0c3c0b181708a571e3c3f3416f92ea06ec115816e82e301040b8430f890e0c3c23d806b0a4f0cdc82244c180223df21f5d17b00223e0219bc047066e1dfa187c4c1054a01ac0d58047207206dc02b8231091a0a061f582f3050108c6118830e898301ac26082d522dd130623e82af80d60abc3f3448d8cca3ce223fc649066f4a249578517066d108e1ce842288fb0c4c265447b80d640d2211d2fd22f50efe0088f70861f1b7c23d42af8f1e01ae03582af0553169c0d0424180760aa421192c90b460902154c03b091a11fc12083be80d701ac19782a9073a149c157861709a2004c46b8fc50a2a0a3c3bf88130dd50abe035832f0076004c0059071061e3b02059c37b031d01ae197803b05520e740358633016501ae197803b021201ac197803b05520e74059c6670026145438b833f052221cc562406b888a0f840358793077e11f415784c10c3202ca157c4450f26168c01d83bf055d149e197866707c201ac2d0832f054a199a28ad2fd20f1138600782a9073a1fcc3b484e125fa3d3227bcbdb0d6615cc2338d2887cb) (ReplayFast.packedGroup 6 0x212a0a0cf4b013a3d32042c0a50af101ae181801e80c300b40308005010a050497e800f001601ac05181f3050602ec18182bc850702fc12ad2a1017907ce00292fd00264a84141920c8147003c401895b05222524144885e81370f1c1c3907e80d70504030802d03e601ac14785190f1a4abc409855b019e119c051406b83e60504005800f0026018400292fd010a00b401d809b0016003c009845920f23b240358675089107ce030802d007607cc2fa831083e70504005800f002602140308005005a00ec0f9809b803e026c3ae80b70a2907ce00581f3092609521e3d07f029a41c20f9c31303e63aea187c00525fa256a04dc00500021d7454480a519420ffc388809a82830184016830f01720504333430f861e418a15ecf451d820ffc15e41418282003c0058f3d1d720ffc2be4397a3b202e486b430f80c20214187802c8623056c00f430f862202d4187867525aa1c743ba9066861f30cc1874311816a04761c3905e816b0c4c82e408580c200ec18883d3010a4a848454085800a4bf4189811d24060e1c05a8313010a480a08ec291072e0e1c08e84cd0eed047625f921904e2155400581bf1e3232841ff84e3023a21ec8764397862641ba188c87700c10afe01d85b880c301840ad802c857b12dc0ef80ca8553004c8e34255889a3af2113c03d17d907ce379906c80c3018401692a1001e30dc1cc92391e89076e0078f9080c300b4030816f87320aca030c03b003e076c2c4800b002602a401681f308b2018478b816f1e2a1c7404c82e11e2619d492d416f99ea33e436d816f1e2619d415f4061805a08bc38e82ff00c210820f9c00f002613620edc00f002600ec062802c82df1b3c25f8023095605bc27182e125290186030866882df1b3c01f87a309561bdc17f874b02dd03168378b611e8501ae650806b140d02c60ee8254815300b4009800f20ba2d8479e406184ea00fc05284ff040e018407c84d480c309d439d84b6805b00ec016801f00c202a40628fc9016e003c79580b115461fb44628fce818b02a401d802d003e018405b80bb0026003c0058f2b1f963eec7e48ea71f8a154465085190976138c48a40a9807600b400f8061044e07cc05480bb20c6425c05b90130e2a15240058ec1002641c423581db018a41fc15e83ef1c221a4c04b40a9802602dc00282a9078e0fb41819241018a2a8c10b81fd0152070c5f992b51096210c4248675251220f4492901703524bf4147839721521b3c28d893a815300141f2800b00260c4405443eda01a41cc1f68590878f423480887150d6d0aa6832906124822a8c0e182171162419a0f9c227007600b400f80610176004c00581f320e222247608387140e190483f84290b9e42620f9c0b70026002c15480050a2a0e1c0f983c70ada11bc297828f0a32156c3d988a1034e1fba297c00525fa28121e3c00b05ae0c448078ebd078e370a0f9d07d062207ca28ad06f201a490455192fd042e41d483c851519190aa682e90611d720e1c503864120be10a42e79066844f00ec016801f00c202dc0d58227001e1e6443b8724844f00ec016801f00c202ec0ec822700c20e1c01d802d003e00143f9800f05523d02113c03b005a007c03080bb0a5e004c113452f86261fc2030c03b005a007c030852f17de1472297c061087d11ae845908d202216ac27c87152121076e84b9013154617e484c884b0cea076a030c061007600b4235801e8a2b1fb4462450d806e1452239c50b05e10186030803b005a007c2109241042e004c83983ed114d018601d802d003e11ac030431185ae0c441f9446b8732107a188d2af0a5d0aa67a1924108de4bf410b80c71e99018601d802d003e0184009870120e100a623584730aa600a2030c50d00c2003c009803b005a007c1888f3f20de41e4237830324820314551821705510c46009803b062241ba1f6d06f0cea2a8c83a4311a48211bc10b80c680c30c442b5800b007600b400f83ed0b46018476045a38e023c6a1f6c2f3254241fa188c56b0732002c18883ed05e615b61cc92fd210d0c46286800b001e00ec016801f05ae0c441c38ebc86230e6465082f309c6370c7a08a7f062115ae009803b005a007c455906c8aa33a9c1798fc68a5f0a4442581b5042e490228ad2f720f914367e1803b005a007c333800f0732418479e804324822a8c53f92f7042e419c82f86750732076c97e884b081606d2168c3990d710aa636987c105a21b4c3e08707055112d652a877a884700dc97b43eda5fa3b220f9d2fd212500b6950802c815341cc84084af1d85024e808907d211a3afc8378715004e4242016c04b015200ec25a842303e600b428a8fca805b002c00781f3000a11bc1f6852f0386143414781610bf2121c42592af0ffa204c9708079179e0f4404980ef005a4bf4790450d800a200c97e850c8a5f11bc00288c7090e14ba1f6c00f002600142c4845910da0fb497e82d8898f115c31892d485b315ac96a41f38026003c0f98fcb1f9a3cf482e830f0a2e30cc52d867511960b6483341f3800a11bc0f9846f0b1234a41874423801e00ec054804b096a042421184c70c3a231c40181c315da14364ad8291159a252428644c78aa208ee0e18589001e004c00292fd0476193443b8c0f0cea131c2b5cf4d20f2127485444c78016155476384af047908ee007908705ae))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c05391510152041a0c4c2d5057d044e1e68113090a062215fc283014e12bc2db42b592a245f214ac00b1d5d0a2621182568507029c14182d520750a0e05382d50b7109ce0078f9484df142c26d426b80223d4a12bc8211f32003c8b84245a182009c86742239d72002c81a40d381a63cea0f4c38d0919029e95080a6838f1ee48064193a0f2004c82240a7873629cc05341918daa28ca080c5851a89029e1cd80a70172001c0808191007205d640b81e91e7d0406053840d01520e6c05380b9000e00e433d40a7820212bc0534141a49a064a053c0a71f7e029c28e4101814e3a9c0058fbe80130024005800f1d1d002675580091e5d034e0048eb6814f029c805840d01a6040486590c90cee088c51f801e8203004c005800f020219dc7ad8ed501e643aa080cae32031034e06990b90202041e1c38174820312fc1cd90bd0022221c54c8f5281a724240d1814101a603cc3cc40d38016172476840a781a6068c0a08107014e04048b6916b22ca45a433b829717b22b3428581c717863baa080c1a30282002c3f980f31e1a3c3c0808f0a814f068c0a0828f048a095c6f691ad2356469405380b3129212bc134cf8300123bda12bc28f081a08ec111801e848b068c0a0800b03e603cc1228f230e2a3ca2122c28f0cee21120f9c00f03561c92083c0d30346050408381f30b92452a0f9c00b0fe603cc75c4107820e034a079c3ef0cae0f2c07983f0820f068c0a08175206612fc007905920b619dc149823b11522a940f940d381a6091482e828f081a095c8be917b0476007c021810684af0a3c3f89079007213844a488c520e909160698013206a004c822828f0026205c4a48039016615c211dc16105de0912069c23b0dde034c8d7423b84761ba4069c0d310760da40b48285037e00e40cb825707d6003c7d1425784d245f48ba825722f109a600783611f4a3e8412bc6770c3d08ee40e823a848b1634389423b8022004c2068223003e058411d86e901a60da42ca81bf1f063dfc7bd867707d60a4c30f423b8476034c171423b8166456c8ab91550b1a24e2111c39b03ab02ec20f410789c21d8a054c531130602a2080c2970cee23f2059c6750cee46a2054c295098602e429881910cae02a402c81010166041a0e8c6750cee47ba0a0c56903a2050436281d4828315a43628140843f06ec11181d683e70e6c54c8f8880f701ec1d940178172005a03fc07f11cd078691f8fc483ab13d435f41998b52189a0cbc39f103d064e33b89ea82eb095c2e4414385de22ec5b44141a56e333c248845f03a1034e1b182291076194c39086bd03a902a629881910cae0eb40c9860d0151031627884da815333a40f040a7852237449298bd90d022b34137826b067217cc0e2824481470e6c54c8806805b00b401d80272075024e4938a5a805b00b4049814d000a009c97e8877206e41148218c8f095e0a443988eb50c8e0f4439e83ca812700b40308005004e4bf40499039208a184c3db85171196296a049c313017e12842a18093002a40e482290370f6e232c14784530332497c18483f311422044492845117c61c34164855d14a1024e0d580bf05621284147864f028601745e54061804e40f2016d035004f00ec0308027211a009c00780a901a601840169097073e07cc84b800b001e004c05d88c720e63d1c761828f18721f7422b8536804f003c00980d3005a00ec013908b012602ec0624093807600b403080d30152004c0078027018a004c007800b21161b5c05c8891012641bc7a185b70e2a17e461c909110961f7427c84fb255e113c15a83fd043d009e005800f002602a4069802d004e09cc0ba81090386201405b87151d8241c47a2909b09f60f441f7907f0fd6027484e4027805a065c1cf82b30152034c051802d015200ec0cb80b90002003c009806103561c542fc884b10924934928823b004e0ee40538f3f04ea029427f820f122e15f43cf894f0809029e05c8001014e1f7c0a04027873e009c3d6906c804f09a47a080270e4909a605c8001014d08ee00580130ade3b1c2968cc51d8a10a433a841708ce067a0cbc00f002602a4069802d02ea02f405f80a381461bfc18740a981a600b40cb80bf01520004007800b20c602ec79e8eb9014f09d4053837b045e19a20f9d2391e8d065e06988ed015105d67a28b6120e105be1cd87ac81a70a2411d8197051e0a0c28c80d3038607ca069c2890476065c141816f00c200b43a982bf04d20a3c03680d302ea21ac56242bf851e2a4c4574283805a00ec188823b032e0a3c144816f00c200b414185f9109249444058264850716241418395057d0a0e28d82d7099109a600283e4832f08ec0b7826905b105d628d878302ea065a134c313000a1d4c141826885b3018483242bf800a4bf490f423b805a00ec188823b057e0a240b78313000a1624007845925fa41e4337867505b108ee016803b062200b4030816f05120afc11d839521010afe144816f005a003c79e86150b120c4c82e866f0cea08bc41b9066857b1624337428987a605bc01d806108c90a0e0e182970a3648ec3c1819706be212c26788132512255c06684c509924cc42ab85bd09e507ce2fc81f3159905be016816f005a00ec15f803f001e004c2b78f3f014a08bc38e9241247a20dc04482e1003e119c83a815f0b124b4a0f9c7b30822) (ReplayFast.packedGroup 6 0x3d2027c0a3009d06661e3831320d904a634381290331013e027828c82330d8c3824113808e11da027c11300120b5402581eb0026002c027811305aa012c78388011e05013e027811305aa012c1884113809e089416a811902260e1c0f0411385aa0464009823b02260a5211dcffb045220ec2e689ff06bd089615483870449044e33b8112844b0b54027800b02320e6c00784a906c6089441d801f06162a641428e931d3a08ec7524137888604da17ac42f085a3df2154c2d502321612027c363009d090678483131e05013e02782f522be0aa402782f507322a6412042f5809e1c141ab41f180020f8422281f10849013e1b1804f20720b5408c81e900720bd2027c705065e046402785b6865f0cbc080800f00263e5c01c822900a607ea1b0c22900a610d2027c1ab0e56013a120c24122bd0d7e96a86a90b3a1aaa1aec00b1d950d5e02582228437012c2db41078b36086c0834345823207a2187c5190c923124957830e8673003c3ae40938a2e024c38743358a2e24ea18ac04b02010c460058f0e861f138c58b81468613003c7a7427384e645b2032c5d300c90bee0078f4c85eb001c1cc810084fb497492882ef04ca09f45b142f387ae0b1212dc489095e079412d42e38bae16ba02bc61709a2015a16cc39f01722a020ebc03904ea0bec0fd82ff03ad0b5e19b83ea8593081c0fb4209850a0a84153887d041206ea15fc04708fd0aee3ab82208547085421a837d06090a2665682a10e9d0a0e22b857b041e20dc2da8a5684df0bbc223426b94fe007a11ac04505a1087e2218cc482d705ac426421d8c7605d20f9c2e90ebd072e26583be82d7112c0b5820f08121a6a0dbc6492512146419a889c834716a448e868708ce0d1413783c4822707142068113034618040db8235131a323c0e781e9006e115420941b7829a10340db41c5809e009c0e28677215e19d433b800b0522009c20681131e4e25240078ea4838b072c00581c483972b8c027c00b009e071620681131d91013e00581a3029a013c400840d02263b2a027c04f070e003c2068113038a00e40e5849d1465072e33a81691dfd071674c8a3304520da42e68251043a1de40fa404f8742053420681132566192492e9319251249440e2866f0b1215d454482930a3632946e18dd1009e03320e2c14d081a0e6c0038043036f303c00f41a3881a044c2c2414d801240f4005840d02260024760404b895e053402581190169012e02581b7003d053608c80092396068c08cc4af023104860078f428233012c0899027001204648b8814d051104662dc8113895e012c0f9826b0232044c839831515ca142c23381cb20f50466135821f038a046408981750c924acc914839b14fe0a0c090917c850717e4806426b838a009c81b421f8096007a0e2c1c5043e09ac008839b001205345348f3a84d7012c0e2901e843f071482541f3803e00240a6839b14d2205a0e2c04b037b12a400f41b7873629a40ba404b895e06dc0259060836f012c0db9171073600240a68a9904ad06de009906f009712bc025414b806a174c2eb8642809705bc0a5804b037a135c5874153956603fc868414b8096044c60781198cee41ea089c00920e1028e01c816880fb0d8c54c404b8e56012a029c2ff045211d2025c07d00120e6c0298365062a0fd4572850b08ce028c2c48a5b0b06233450687e3082a25bc2cf815305ea10bc089804b15323df2089ca990225014e03e80a3036e07cc08c8753073620ac37783130b120e6c54c821f09da20bc00888cb11a63dbc6908f7b1f0248a449088730e62014c1488dbd17c61c2c92f81c50a26052a10fc0111efd07ce08c839b12aa0c4c0c88a99098106de03e80a30026046608c915d004e46bc60786750322473a08cd0370b1200240138119236e46f450691bb04e21ad4029411993ee0a8c10f8c0f0cea08a417c827503ea003c1068f9e814701f405f81190146068a0c8c229054606440eb40a380fa02fc051811883230be42914119801245cc1cd88d7032101f600481b7194e0c542858ae508ce0fd408c8563079e054c1cd882b03e6296c2c186ef11a601f44399101218e440c1ae90d283e7054c009836e82a7054c2c19177009646e20dbc1b703e61bbc03e83130736004c54c826a83e706dc0dec0090e06028e004814d014506de5068009036e472c8ae90d523a647347f991d1004e146c0b091af0e6e1a120dbc1b7181e19d40de90bd21ce06242ca800f1ead06f62c481bd03e645ec8ba8fe90a361a320f9c02703e6171c8de8363001e0ec20f9d1b7242216541b041bd9ff2164c90a41b7801245cc906920721ca054c9058ca5052621ac47f89210379068e00487028323003c54c8f9a8313433401390bc82a746d401391728227369c30840f387a203ca083c153027503ce55d87ed052e48ec3fc8bd6801305bc00440cf8026432a054c50f06ae1202053c87f25da0d443964009850602a405383e9019e111400440a7814e3f24054c2d5014e40ec16a80a8819f0fa42cb81b707de0f240a3848508bd02a60548191014e424a054c283014e02a417985b68153041c14180a70152068c067844121b1033e0d180cf003e02ec1dc850d03e5033e067850b0225033e0b082970346033c005800f10220aec42480f324ea3c72089cbc30b6d041e14181070b2e044c1f441078312)) (q (ReplayFast.packedGroup 6 0x184c5f640a38022014c8cf804f22a640d402a91990ce607fc14788870e09015608980538022014c81d846f00aa45cc14d927703ce29348cb9199085210bc215820f1ef1014e029903a810300e422b884d041e0edc034869b0bba0c843d5405380a6015e237805586ee411a029c04f002240d402a86ff22a6377c6ed918b053611bc0298a4d0a8e192455d9245008616fc2f492af0fda4b8424f854d05321d5202ac6d925a9014e8c5829b0f1200762379244802300440049038802300440298057073e29cc0279033208a014c81a82910efe204c9578081002212fc0ff80550146007447381a28147020481a8291208e1984820408180a60044231821f010207a4041c00901050206221830a80a70044669903b00a619dc82340539b4a004600480112071006e01d86e880234a841cf8a730022006c8be86730cee45dc0a0917080370044051801b00a646b433991a680a700cc0ce84bf0efe204c02a888700a605d202ac19d008e050c1d18467123a0072029c4cb033900ce8b6867322cd007606491128037004400d91ad0cee041200dd2a50da2006c00e81748037028c81a82910022006c10e82911292095a00dc46f0cee46941ea8b8b042e20dc4a8401181464a94368801122ba45ec8be91790522006c8bb878b0cc24acc917910b2452240c95c8043036a085c0fb81fb03fa0b84281401b802245ec051813922b90046952804f01460e7c00d80530022464c8b58033219202e426583ea806719140ff4011873e1b44029801100660a440ff903a806712fc8b08025121a072a012c51f01e600ca008c39f00a640d4148812903fe0a441cf918f232246343308011004a007c08c8f7680a71924926846f02e6151c6ca9245234e46a428f82f50b1a431c53f911280374a9436880a300a6006c8c9839307d5006e3688055003a0efc14892b3159a48cc91481bf036a172c10b83d10036143a02ad03505224acc91481b5042e07fc8c880a92319014e95286d108de49dc02991a3003a0154526405388de49dc95286d101460024062805301024692029c40d0d820584214842b0d2a083402941619b2a06bc45983d124521fd200ec6c1109a083c218801c82872fc427088a4810311bc93b840d073e49145268ad90b1a020413590c4818b11bc25f91650a8e49145268ad90a1615cc214890d0189050631d87e682730a444a4852a825307fc8ca411994fe4302082d1930c760faa054d277190e1a02051c04f0dd1024e8ae81e722cd01f68618009217d014e3d5862b0c6e125c054404f80a61bbc03e805301264584051916d0cee013c7f38da522b9028e95080a2812701f4029915d01464a8404940a380fa014c8b1804f00fa014c7f381190952458400f846f0b1234a48b5871b067e42ea029c07d00a63efa049c2a502510206292918c80ab10bc7c0405380aa014c027807d023220ec25480a3050a007c12b82b508de050a02ad2a100fa40f402a808104ce48fa040c04f00fa014c02a811922e202044e8801e810311bc2c48d2922f608a41b8871b13fa45dc14a8c3080ab274403e903f009e01f40298055003e020404980a3100d024e02783d5003e075c237858925c2227c45087e3250610541d487fa810345cc8b8846f0b120cfc6568d29217a142c341917a80ab014c1b080550b2a19ea02acbf70452011c0fd87790efa1aa45e3869e80a7013c03e80550232014c0ea801f208e06e4438924d044a40ea02ac07d00a607ac02a8119009e12a441d8369003e1e2414281d301021c6c81d846f0286467c69491ac810312a43c4808110760a141148093053e08340fa82e106461c4c132869b02c221c421490c10282432a049c22910760a142548789086e0d4c08284672076050c8cf833f2195020641d822901460b0411987e501021f3c317860b26262d6a040c71f033a192413e924d0271014e0f5809306c2013c950839925fa02045ef83b90452014c41d8191086e07d41a98db3020a1a4424b837f076d024e950804f00fa07ac02a8bdf0232028c4e882291076007c3f282850f6240ec23780930cea374452684330e99024e03e804f2332024c0de41399f06465409c91a8833b02cc8ca8673231d04a60898047025208a410982a30339075e03e903a837b01f408691a6837312a441d801f050a29ba0aec48b0dbd01f6051843f0026057482e81b9073201f20dcc7f302bb013c0f58119037206f42dc839f097e091c2c7801f02ba11bc009907b0cee16341778a990fd2058446b415d88de004c1cf84bf03ae2a640ae8192848f05d40dec0a3037a06e402792a106220c220dec119014604820dcc1b90232003c0278247071a11bc051838d1f7219dc922858d03790e360518fac848f06e4027824701460df623783770611091e0dc8119001e013c0518fb506fa3ecc254883b0e36007c14282471eb10df628b84a91076170400f436f9a52064a0dcc1b9014610821b2c4b5032506e61cc807d0952013c1cc92fd0232007c00781211e8a0bec2378b7a81070204041415d890e235a09cc46f02b9020e09c87590886020c26e81b883ab0e640ea435f80860b42197d09314ce4242188c6771b490c2e27883b685530fec36f409f88de151c04f9244852b14642378582847709c4338422588de2da20f5c0a303d1013e0279039014607a40f0c2d5009503d64ab876f257e) (q (ReplayFast.packedGroup 6 0x119c24a813f195a16c428586350ba2008c26f4157804e004433a840d024608bc01f871d1402490417082ff003e162494891a70f8215fc08586af0d8e119c10a8473195902ce0ab8195002602ca0cac19502ad066e41688750855041608287cf0d7906561d0867700260044106812282af055c33b8675043a411a0abc2910cea19dc2068157001e42ac4a48f4e82af00440ce822f106e06e203cc16f002100a6014807900ae053633b821280f3053402b864925120f0410940298052084c10f88fd00f2097c01481c3256a085c2dd858706ee321c5b140798386087c95a8217157621cc42080788053070c10f92b5042e2aec4398841005201e613187d102ad00a60e1821f11fa4ad4147828b050e005410480130442003c10b925d127e4acc47f8649255e2aec3ff825f045200a432d865f0d6212941ed86ab0d52119c3d88377248a29341e2876b0aee160433f8521087622fc46f402984e200a40ca819b0c461ce44958863043211bc03c4029805208c42a783c28453087c47e825f03864ad4147828b050e0054104801304422aec4398229256623fc46182170c924a246b78ad3126e2464119865f07ee285c83f4233a4ba24fc95988ff0462196c35884a50d561aa435d84670f620ef433f876a846315640144221a56623fc4618abb10820dcc11f82390cb619740d48b150ab2097c39c892b126624d498f88db10b208841f1849b093e2932110c649255e0f641188377248a08841e2423188da1efc478857716c508a6172826d04c508862c085208413070c95a88fd050a004c10b8649249a4abc2068027213e406c1108209003e2b9c233800f247a3d3a110c02720f63f546d29088843f009c33b867500260876857907b061242ac04e80808427009c1ae420d841e1e5a104c67d211108063db8be683eb22f415941f1801e3e2a022c48b008a169496441c1a2de009c8fd408f891e023a0d0c22f0e3a070424781a10b66248a0f5c00f1ea9025e31e84ad012d079e1c2825109fd075e128808483ab012c63241d380d61e120e8c04b00163be20e5cfd9200200947ff41bd864200d2065d2b3159a48cc91481bf036a032c10b83d1104906e6184904683130bbc0c44181887a0ae4154412d8cee04b201bc037014a12540c041b18cea206a06dd2af01b506be1ce82d901e5068e901853321c500d601a8620832300d40528237011205fc27f41898b1608820b5ceb11d662ca475340df9632096c06f8af482c3492c8e441439f2a19dc7c8414180121c8c879413da3aa473c3c891d0827307448f2867323d104a61ad813d02661f3417140af807e024404484b1015d041e17487cb020e238435441278f561a5a08dc46f149a0e940d841198996012a085c57f06661dca083c2e90d5d0416287860b0d7903de17e817b027903ce2f382b281930e0c08340c7824240ea062c47b2089029e146903881271684152406b863207c202bc40d0095014e07b804e80530b0c08d40119f7e03240279033005240e40088a0d05aa40ec16a804b02020b540258053033a19dc141826880a720248234011805240e4029801100760c52029c011007640ec008803b00ae014c33a801100764104025828280a70044029803b00af012c0f44053802200e4257872b1576088c270904480672064053401180a600a4019805700220bca02bd189056a45f418982808067411c821803300a640d402b8039010219dc2c3837715764974943847108d2138449f84bd1ab60f7427384eb05d60d042724057881a0d12029d03b05aa00ce81c8029802240f406280530052015c019806b17be11bc1b2867522d6145c94084e30046459a035c46f17be0dbc20685730b12007c1819241178a085c063917b03ce469a019c04f00a600a402b846f081a01ac19f803316de042c3a18127013a024c85d8a67054e000c4ba81f280671034035833f013a11bc656850b024e03cc0018a66805300cc02780530076458401d86cf0052464c28b82911056000c17384e110fa4abc94489291be60cd4387846703da3092014c03b1baa375c04e82570f8200ec367875302ca00e413a8029065a09143a182a10e4d00ce0198105206a04648ca91930a2e0a44121801f00861384469892909921c3c3b0876524a5046619b917b0626132c16b410580a62c3481d40db850a0b9a051c2f70d95015694492af01b60f12019c053013a01548b0916b008e0afc27b803280ab014c04e8527232a464c28b82910486007c02180a880a70044027805300aa01848a9407f8da6117404c405580aa013c05186e880ab40d402a846f00fe015423780530076028c027806b067e32b42858127040203ce142846f05ce4abc92692e1083610541d28675031245dc4ba820880d715cc2c4806b0e65028e05180c9802240f2051c0a3018b013c81940a3814640d2054c4e107f100a6147802905cd028e1cc805300aa11bc97e807fa0860abc822405580aa014a014c519255e204c944855b0a8a1bd426280290991015601d903a80a7004481e805500a6013c054807f08fa453203fc0550152014c0b59035014601fc23e917880ff11f48be91770f2a01fc26540a980aa14aa051c0470461015681a80a300a6011c0278055015245548ad91570f2a19cc88381b7046a42e2054d0350146014c0238231206a014c05180552086411c82080470f2a) (ReplayFast.packedGroup 6 0x47ac8ef91f11fee1a648f3403d873e0e641cd811f006e0a3c1ef4037873e0e6c13b90dc806b005c01a8037023619a201bc035002e02941cf864b00060e7411b81870f8a022447b8787029616c201ac017014a000c01a817f046e022201ac017014a00d408d803c806b005c0528097002e009c01a8211006e00141cc8003073a0e1427480c908b500de00b8027006a075c0dd4035814a01b41cf8399073a012447c80350bc2053c042819103762b5412c80370906073c22d87110cf21d6c1eb896500a22712019c39f00a6192c1cd800301c200cc0888011014a02240bf82ab071e1f0402982ab014a00140018064822300cc0708053000a000c0138111014a02240bf82ab00cb019408a8165037504460708111004e00cc070839f0c960e6c001879b022604a416481ba80cb000c092815100c904961cf864b073a0492094c39f000a192c001839d029e04cc09a831f00d2174c092c5af0a7a17f43964113873e192c1cd879b004e00cc070800500060e7417e8128806703840898011002e00ca089c39f0c960e6c00180a50cd20224049818d071d00ce0708125073a007c325803307360e741cf804d0dfe0e64001811103f62804182834d0e4e1cb42b1853f0c0a044c4d08999136627344e0828f063504961ce839f009a007c1cc864b000617ec4d0811103f6280441b81f713660b841828207035a0d344ce87270dfa1cfc009813c81c3046c00b80e101460ba208dc0030456082c0de81f881c3085c070820b05d1038600181f909de0c74008839d073e007c1cc80e11096209c00981c703de41ec3ce826f20b90386008839d003e0e741cf804d02360384085411b873e0e641ce8112822b053c1c880348227004c3d34111800607ec50081f7068e05c2085c9a9133a06944cf4105802a0cc2047c053011d034e06980f5859e0b3431240d3868e0e040dd831f0069024e0018092813300545584093869e0d44044408f87321ba2046c0150235020e00a92b280ff00540924071802a30ca027c0150c9101060cb8fd080373f0c00a801b05de163402780111f82003c939922f0cc249145b1882325720a2c23692c301ea045200dd2a11fa9005e0138010802b005c00680530082005c00a80d300e2005c00580410036131c8a64071802e002c03886770082456a038c07100fe40ea020c0170016005c00a80110036020c3508041091e1acc33d4083867a009c81d80612069006e00b800b003601fe00b8015039a0042038c00b002d006e04680830131005e00d801700fe026200bc08f00e2005c33b801b20d501c6038808f80a601fc085407180e201fc83040718126044c03f801b0272007c088808f020a0ba40ef80710e96066c10780c6811f01fc09c801f011e00440898013018e2134107883712920b840c58217052204fc5f9884924a2495c2dc8399065d04fe87b82d123fd041608281fa80ef1b3439f8a77112e059c20c8729080201da09cc109011e0044089807f0036031c426820f09fa0c8403484570b71024e047801100fe16dc049808f029a0042089c07f0072044c01f80110072006c184410b80362ae2049c05300fe006c0858efc80ff024c31d813900fe05d209cc08f008e024c31d84770cf5024e04780110036024c3398309012619cc04780110026006c152907a8127023c008800f1e92023c00880130686024c83a408f811e006c117813f027220dc0a1867704e5050e117801b011e04fc09c883703b64582082c6bd069a07cc0ef8104827f023c0a1813f207504160388745020904fe047822f0036003c09f88370131050e1178053003619dc33a801722b6471441b81f0827f023c00d814300a6006c7a18677002e3e2a089c677018d023e01f801b084e1c74117848f1402023c18281830f49042e33b8f00813306c484786772155006e02980990036026401d827f0f0901fe089807f02c5036e17c873a8133026401380110246020c10780c7002e40d2059c2a10a690266029808d0132131c3c2409980a61ba2046c05320aa19d48274083804e40ec33a801722cd01fe2218a07010500f601e808c80c3005c03f80610e46009c008871d05c249cc8224061813210340138011045e490400f871d05c202cc030858915624a440ce917a8167009c008871d05fe00fc1178a0102461b4c3e0857f02161abc3638467042a0cb417887450a161c9c06d83c48133009c008871d05c249cc0ca809880ff005c03f80b302ae1d4c09f4157804e00441cc92fd0e3a341c8c340b3804e01e203fc02700221d4c0b78123045e1c7403f81fd05c202cc0e0842d24e6461c3e0857f0d5e1ac4233868a8167009c008871d05c205bc0869273230d005e0598017004e00440b79038827f009c008816f0246070410784a680ff00440b79182802f02cc0138675208201fc05980270022048c01f871d041e0264086813f207e018429681e9208a410c00b829109c21cc4494870d0a3e401a09fc77525a9026601380110246083c0ba407f8166055c09f8099004e0044206822f0e3a4904170801f0b124a440ce917b00fe45d20cec027032b043482240998166055c25f802700221034016822f0e3a4904170801f0402162404c9044827f02cc0ab83130742009c008840d024608bc38e820f24820b8400f858925220fac04cc22f2482048c25f86d30f8215fc04c86af0d1e)))) (q (q (ReplayFast.packedGroup 6 0x161c655812c809b00541874037802a2a9201ac01524b100ce00a8aba805f005404a402ba472000e04780330056000c38e816501b6034c07c8037005e17b401a4003845e0294001923d010e022201ac62502da0e64325839b0f820d9c5b88726805f029402980050c4a05b401a8ac301d200bc04982ac806b000c0c2853b011500ae0158034807b0054571403580220e64333801500222b8c1cc8192805f001407c82cd01d100ae015837906f609e4017803500560dec1bc81070a2100d6015820f0a2100be0158511006600ac153801700220e7c002839d005e00f402d801f009a016401a83490696014407680ad0d4500d6008800303f6085c1aa803480b70014001817b05fa04ca02cc379002e083c3d48399073e0bb4008839d003e01342f2805f00a2085c1aa8349006b043c0d3803480a30e7400b839f009a000c028403d802e00cc01582a7005e0044001805b007a175c0a8822d00a307ec1a580971352259c4d0899900de0dd201ec2a706f20014001812501ee0ed2017c64b0e7e225c039868f00ed00ae0198003007a00ac017805100b228040dd4051805e00ac1cc8003073a01440dd8325064e0ca4034806304f602b4032841c80a300cc00282a101f203a4285805080cf00546424051802a00441cc839b073a32a402881ee80b30a8407c805880cb1764416845a80b301941d3402f807a000c0fb802b006600bc03380590a7214a40c7808501f2082c0dd408580a600141cc839b0bc6039415081e280b30014325808500b2039c316860f09bd021600a839d002e0e7c026801f0022192c07c80fb01a206ec5b284df0e520cac18f8479050a03040874067805e07f4015801700660e7c02980050732192c1cd8003073a019c0dd81e306560c7c099833b027616bc31a87510bc6035c06c872880cf0e64019864b07360a8407c80650e52142c29485e3037e0054008839907360e7455d884103520dd407580518a8e16e2017c02b00660e64325839b041606ec15080f900ca1ca429480850bc500ae00b839f0732192c1c2838b015600ac0288211016209440178acb04f214045464051805602ac1c58385007a028403381dd00a200ba050c64b08c21d041ac40678156000c033806300560e2c1c2801700660e7c00283990c960e6c3cf802f037e079c13c8acf0df60284180817d0a7203b414280a3802a2b32015c0ab070a00f400b839900060e74015825104b2019c03185e110ea1a5c18b845a805700f4055802f006600ac07d820700a30e641cd8003073a09740338063097217843cf86c908b500f600b803307320e6c001839d007a0e1405582490496093c015802f00ce018c07d879f0bc212cc0a2812708b500f60288217002e00441cf839d0376028c10586cb009a0c7404b803d0215025e00b839f07320e741d5408587160e7c1cc864b05a60adc37b85db0a0d0146019864b00ca0a843948529002e001407c80b30832085c04281250baa17440284085806603e410b8085007a00aa042c03301f2085c002864b000602b40e78151027607b403485d90bbe01465dd827b05be00f60df8035802a4ad2019c0330732071a019c015006600d4032803d07160e7c325839b073a014439484190dc2141424b86dd01fa0a740df81df256a085c35588372625014600a8033006a019401e80110c960a1416582cf059a00c404280510806159c2b086f9012e030647e83ba80a300cc16782cd00620f441428051073e0e6c060850b0a7e055410b8406818300cc16782cd006a00f403280850596014404b8011073e0e640608519186d03060d3899a810b192c0714051806600d4032803d002e00441c1864b00a20a1416582cf059a00ac01880ad0186021407880c0818700541cf83990c960e6c20185670df203ac83f88fd0c362692060c03d00a20b3c166802b015a00c4165806507060e7c1cc839b080a02142cc80eb012f269c4c880c312e102161cc839b080a0e7c3768505081e0e7c1cc839b0a0e16643d580eb135a26a44d785090eae488a028c065073e192c1cd879b00a101961cc839b05b60b743a387450bc501461c5837b073e192c1cd87290832141429f85650abe0a7415b82d301d6268c4c880c112e100f61cf864b073600dc07a8729083214fc36185fe806f0b6c16e8624806b0e7c029839b0a860ac401a803d002a00d41cf805305620e641cd839d006e430c87790e501fe43d408280cb11fa192410b81cb249a20dc0b990fc806f0e7c1cd8543010a145c03289b1004e10e201ad019073e014c158839b0a8600d40289086806b0e7c1cc8148806700541cf8053073600cc2a182b1006e00d480c8097243a47ac14780ca812f0e641cd81c900a30e6428c89b1051e0c1a01ac39f006600d402982b10736150c01e805100ca021686b82910dce26c2032c39d0a2e26c414890d90fb2437a028c015006e0e7c019839b21de03fc065403d873e0e641cd82971362147c28d824c806f0e7c019803500a60ac41cd8543002200f44d88051006e019428f851b23b101961cf839b073a3f5c86c806521b5014600a8ae3073e0e64028813107320e6c28c874880a30e7c1cd839d21e63f7488290ff0d3243ea01ec39f07360e7401e805105221504147815321e63f741b5910480a30e7c1cd839d00a20a5c66580ff21b2019686b871921bd01461cf839b073a) (ReplayFast.packedGroup 6 0xda01dca9f24961324271904f0ae60edc1fd815d2591001601680150062014c00c84bf017e001401d904f01e601ec0c08045017900ee00c8015000a00b4533851900a6006c1b585871f821c741708aff20b100de0298031070e00b4826403580a600b482d403180a61ba4016c02d005f008400d8019062612fc81b819903c21612010c01b002a0a3c01781b50366013c0df8217002a006428c801b051e0c4c00092af10260f0c2ad86e3019a0f44233815f00ea03bc010809100623ab2017d229010500b601d8387005e00b481c402f8032005428c8066805b00b42718ca1002a0e1c00d828f015a3af2016c387006a006400a8037005e421c016801b051e09840758b0d058a41f2017c019005e005201dc3d1028e138c01b838700760b1c053403b828e138c01b838720fa00640a384e3006e0ecc2148387003601840289088806f005403b8018805b40e401390888037006425f801b0626457401691c700160784120402d809e005400c85190626006c8ae84bf06c601fc013803723a9006e012811d20ca0d8c00d4025802a013400c401ba092005400c801b0a3212fc0168313004a47540278037a51201540b04025802a0064026801b803212fc0168313003600948f091c71002475a012c3570037006418982d522be01f48e34019806e40d401d801b006e005405f801920d2102c059802520c9006601b80190012417a01dc019000a29ca01bc01b006e004438e82e1012a005201bc019032e00ec00d8027002a0a3c01b809505de42b201dc01b002a0a3c00c80bb012e007a00dc0532066014c8248019002a0014391905901c2207c82b40198032014c8289063002a0a3c059803b0036026a01dc015017e198c05e40198032418a00dd0630036005405f80bd108e0a3c0028037213604240598893004a299c84e4019802a006400dc05320a1006604a880b0021005600c801511ae00544f640198076006400d80b9002a037200cc0190077006c05c80152079006600c801500a6235200cc01511da009c00a801b016e02e400f8005213e00f4177895b010e299c84d4015802a006406d4015803200ec00a80530f0a016e00581e500963ada00cc03b002a006c02d81e501be004402f803d03d2006417d405f802a006c02d803b01be00440f287f280b70054025805b0b6e40ea02dc01b016e007c060803b802a0c5416a801480470b540ea401580a60054374801500a6008c82780c10075008e00a805303a5005600a9035002a0c4c81b80150022006c05c81a12076008c00a80010152004438e82e1007600142c48061208e41140588a6720850056011803b002a03042c4800500de0074042882303de119c0fa401580e2009c011803b0626006c00a906f066e016c0138313001e02247d2405b862618ec037807320f241ec83a92b90b160bbc2e1805f00b6032483b4015804e02dc000808f00d201ac84a908f0b160bbc2e1929100e60054848408f811e048200ac0152125023e0138337001e3d3c044c2ef010e003c0398f4d002a3d2a038c071016a418403ec06b0fe501c6189905d004e2004835403b803602e401d80e5003600ec18980b7204601ac19c403b816e007a011cb130626006c05c80230332471a011c02300d6029a011c0c120f9005636680148037071c04493050002006c0b488d48037029401d8089017a007c03e802325aa01c426983b7028e3284055842907a2023c233819f00363f6a052c089017a0004039808324a248a44638723014a432409790ba814b102c059408980764044011800101d201b4091871d045e0c7c095808904a60854052900702120014005816a81d301f4073c0d11f7501f603e8079217d01f601d800b201e012c758407180764042011c07100460952038c0e70076014c008807d013a402403890112016071401e90f280e3039c03e8197013a03a40688fdd00e23f62074c07d032e00ec04e90fb00e243d203ec0e70022014c04081eb01ce0204008807d087e00ec06880c680fb01f480580050c9a1b6437f80e9070e403a074c0bd0212004401d9011005217aa03ec4bf0012065c0a0839700fa43c4148803681cf00043cc815900d100ee01d806b0f3100ee01d900c819f0a44045403b840a00ec0299008807700ec33390ba80772a0c46b803b006621cc06782ef24be004c86187232191032636680c881cb068400840dd80d60762034c3e708ae213410780dd00d1038e038905881b30b54827405780ae31c203fd1b3062646ba011c10d01b2014c09b807f209e038c0e280232099038e06c8053026e01fc01181d12361036603f80da8047008c03fc15b002d008e086805301b2415c01184e301c601fc82c40e380a64a8482840d980a641240298137209e035c06d8053021a036482c80e1852600da06dc053206503660848767044d01de28c807681af03447e04015802a062200ec0150039009600a802481a7005423f40d1802a3692065c0150a8d027e00a809e8193005415d40c3802a06da060c015057902ce00a88fc8163005430440ad802a1eea055c0150cd9028600a8b62812f00540ff4095802a2b1a049c01506d9023e00a922a811700546e84087802a496a042c015248901de00a8c4880e7005492e406f802a48ba032c01515b5018e00a841a80bf00543b7405b802a1dc202cc01524a5000e0018a9880a3)) (q (ReplayFast.packedGroup 5 0xde778802b100d00be0338f4a801300dc023800900ba00ec017823c8077002402380d1006f015c020802f803a011c2068037003e00bc02f8009004e015c027924d20d608947e1403780be004c021803b20ba00be02f803700a2004c017801c80a300dc02f807324a209c400480470daa0144131801305c21c747e2403780be002c004806b008e0e7c01b803101cd00de02f807324a20074013806d0476003c01b8eca80db011c206835f003d002602f800b00123af400180a680d7017c009801d00120e7c018806b00da3fcc00d80470196014428f86d523a501ae00e839f0062017c035806d851e022c0d380a280d7011c0048fc301a2417a02fc057002100fe008803f00764572023c05f008e0064008404780be011c01d8069802605d400580031d75019e0018ec680bf40ec009819700be40ec0339061003a009c039890500d2480490291ff04e21e2c25187150dca138c0d14069803a009c8489095211a170c38a801f06be404202fc05f211d019e02f908f20c2007481d802700ce138c0cb8073120a424484a827114bd019e81d85b7194241ba02fc197123e007481d802720de02040634055808600ec2dc4053a0da42043e38ebc806f000c7a7402f807a41e2016c023001e0074013803500063d0479580c706fa3d12011c03f007600ac0ba401d80a60072003c17900861c741178123006e0bf40578837187e2b040b28103092a06ec0178007151e16bc32585d11775007600e805520a10076011802d209e0074374835f008a40247e0851901950076011802d209e007c2c4801d1f821ba402dc3990061008e8269033004601343c2405580124134016904f00b6035c02a904a80bb1b44028405b80aa00fc01d904a80ab01547e08057873e00c202ac02d011a413a000c00102310146000809e809b000410140458002089a01dc00117d900de0008388806b0004382402b800200aa018c0010565001e0008006805f000409a402d80a61ba4012c001008e2fb200bc0171fa900862dd903c803732a481c4019835e0682001c00100050016036801080030004029800501b20014029800100ae006400d805300021e1200dc0530002016c002401980a60004819400580020014029904c802b202c02c40018002006c00a828f0145000601781ab000a000402e8019038612bc8404019800a078481c400580a600140128020800b00943744001800200dc029802d0032038c018400195da000401680da800300d401b802d00a6001482b801b002a006428c8031005a014c00088d310e6495c00782e11e761c740358fc106d6413a000c01500321464018802d00a6000401d4005800a) (q (ReplayFast.packedGroup 4 0x3c02480150026006c00e800d003e006404382e10e3a015440080d1002d0066005802e801f003400c800f1e9500660198873003a0c3400f835f0f31005600680150012007401988732052426c1af830d202500561cc8a670001004e00482d500960084009800d003a0b5402588010425004e16a821b001b0104004801d0022000400391732216457403c801902b6048c38e822f003645c48be82e105ee0bf42c38b4f217a30fc560825308ce0a240dd4001801a000417d800308f50036000800d0022011488a4001801200048318013007a0072009c01d052200540084001801a0e6400e8001007a00c40084001803a088c0098023004e1fcc01c80011f8641ac00d871901a64182009c011221200648b0815b02de1c74117916d00360b842c388b50a2e321c032400d800e007408081930046004401e905c800f0034014801300120e8400881a1000e3bbc0158256800f002400880370012007403080110e3a0b840b7801b0342026400f803b1dee2b442c38ef5169e001c767403b802200ac3c7402980260044775802b077d006e82f801d008e006c014809d007a421a014c01d01d6417c01480cf210d00a600486ff003a011c0288029003a00ec023802700360e8400580532111014683e80250035011e00d804180b6004201dc00920fd) (ReplayFast.packedGroup 3 0x12010401a8009000e45c4003801d0012373c6e5800d0006013c944924d006620a4002800100c21624049806314b61fec8be84990b8a17c42a582ef0c52016405081170fee0a3c0bb40098012002c0f0802c80170074034800b001a00f40008213018a0bbc04e80871d8d00360068667001a01343f9400d800e00fa001c0030012076401080230021000e0268009000e41c2000c00d0002000c0ba400d82020006004800120c60004810804306be0004009801b001a402c0419233003a009c06180770a8a138c1e883af0852418406a906a80030e640008a67004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35927 : (runProg 6 (evenMask 217) (s35927,get4 s35927 0) p35927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h67 h74 h82 h85 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35927 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3392,Z7156,(R u65 Z28 65)⟩,⟨(R Z1117 u21 21),Z4812,Z7745,(R Z1117 u21 21)⟩,⟨Z1863,Z5459,Z1863,Z1863⟩,⟨(R u112 Z2430 112),Z6428,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z334,Z3589,(R (R Z7259 u10 10) u74 74),Z334⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4973,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u119 Z2009 119),Z5750,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2749,Z6684,Z2749,Z2749⟩⟩,⟨⟨(R Z613 u74 74),Z3774,Z7389,(R Z613 u74 74)⟩,⟨Z1508,Z5069,Z1508,Z1508⟩,⟨(R Z2184 u74 74),Z6004,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3005,Z6817,Z3005,Z3005⟩⟩,⟨⟨Z765,Z4124,(R Z7532 u82 82),Z765⟩,⟨(R u96 Z1647 96),Z5240,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2309,(R (R Z6214 u10 10) u74 74),Z2309,Z2309⟩,⟨(R Z3153 u117 117),(R Z6957 u82 82),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z161,Z3443,(R (R (R Z7191 u10 10) u74 74) u89 89),Z161⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4913,Z7789,(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z1918 u117 117),Z5592,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u48 Z2466 48),Z6537,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z378,Z3647,(R (R Z7278 u10 10) u74 74),Z378⟩,⟨Z1396,Z4995,Z1396,Z1396⟩,⟨(R u48 Z2044 48),Z5813,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2822 119),Z6728,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z650,Z3852,(R Z7441 u89 89),Z650⟩,⟨(R u96 Z1548 96),Z5122,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2212,(R Z6045 u82 82),Z2212,Z2212⟩,⟨Z3041,Z6867,Z3041,Z3041⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4404,(R Z7552 u82 82),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨Z2334,Z6276,Z2334,Z2334⟩,⟨Z3184,Z6998,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3496,(R (R (R Z7210 u10 10) u74 74) u82 82),(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),Z4932,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1955,Z5677,Z1955,Z1955⟩,⟨(R u112 Z2483 112),Z6574,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z518,Z3677,(R Z7312 u82 82),Z518⟩,⟨(R u32 Z1425 32),Z5016,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2084,Z5863,Z2084,Z2084⟩,⟨(R u119 Z2867 119),(R (R Z6757 u10 10) u74 74),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z679,Z3871,Z7476,Z679⟩,⟨(R u32 Z1580 32),Z5156,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2238,Z6100,Z2238,Z2238⟩,⟨Z3081,(R (R Z6908 u10 10) u74 74),Z3081,Z3081⟩⟩,⟨⟨Z992,Z4632,Z7609,Z992⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5312,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2351 48),Z6340,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u119 Z3248 119),(R (R Z7040 u10 10) u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z293,Z3534,(R (R (R Z7240 u10 10) u74 74) u89 89),Z293⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4948,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1974,Z5713,Z1974,Z1974⟩,⟨Z2671,Z6624,Z2671,Z2671⟩⟩,⟨⟨Z554,Z3724,Z7353,Z554⟩,⟨Z1466,Z5052,Z1466,Z1466⟩,⟨Z2135,Z5943,Z2135,Z2135⟩,⟨Z2962,Z6788,Z2962,Z2962⟩⟩,⟨⟨Z735,Z3976,(R (R Z7514 u82 82) u89 89),Z735⟩,⟨(R u32 Z1629 32),Z5192,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2273 112),(R (R Z6182 u10 10) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3119,Z6937,Z3119,Z3119⟩⟩,⟨⟨(R Z1036 u82 82),Z4747,(R Z7704 u89 89),(R Z1036 u82 82)⟩,⟨Z1837,Z5376,Z1837,Z1837⟩,⟨(R u112 Z2389 112),(R Z6376 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7077,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3397,(R (R Z7175 u10 10) u74 74),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u85 Z1125 85),Z4888,Z7749,(R u85 Z1125 85)⟩,⟨Z1869,Z5487,Z1869,Z1869⟩,⟨(R u112 Z2434 112),Z6444,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3613,(R (R Z7264 u10 10) u74 74),(R Z347 u67 67)⟩,⟨Z1363,Z4978,Z1363,Z1363⟩,⟨Z2016,Z5775,Z2016,Z2016⟩,⟨(R Z2756 u50 50),Z6704,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z618,Z3810,(R (R Z7400 u82 82) u89 89),Z618⟩,⟨(R u32 Z1520 32),Z5077,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2188 u74 74),Z6018,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6832 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z771,Z4164,(R Z7538 u82 82),Z771⟩,⟨(R u96 Z1651 96),Z5255,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2313,(R (R Z6226 u10 10) u74 74),Z2313,Z2313⟩,⟨Z3158,Z6968,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z187,Z3449,(R (R Z7195 u10 10) u74 74),Z187⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4920,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1924,Z5614,Z1924,Z1924⟩,⟨(R u48 Z2471 48),Z6548,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z386,Z3654,(R (R Z7285 u10 10) u74 74),Z386⟩,⟨Z1406,Z5000,Z1406,Z1406⟩,⟨(R u48 Z2050 48),Z5834,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6733,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z654,Z3857,Z7446,Z654⟩,⟨(R u96 Z1558 96),Z5137,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2225,(R Z6060 u89 89),Z2225,Z2225⟩,⟨(R Z3049 u115 115),Z6882,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4452,(R Z7560 u82 82),(R (R Z905 u17 17) u50 50)⟩,⟨(R u2 Z1730 2),Z5287,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2339,Z6290,Z2339,Z2339⟩,⟨Z3206,Z7006,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z247,Z3503,(R (R (R Z7216 u10 10) u74 74) u89 89),Z247⟩,⟨(R u96 Z1229 96),Z4936,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1959,Z5694,Z1959,Z1959⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6581,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3697,(R Z7318 u82 82),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5020,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5867,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2879,(R (R Z6762 u10 10) u74 74),Z2879,Z2879⟩⟩,⟨⟨(R Z694 u10 10),Z3875,Z7482,(R Z694 u10 10)⟩,⟨(R u96 Z1600 96),Z5173,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2242,Z6149,Z2242,Z2242⟩,⟨Z3092,(R (R Z6912 u10 10) u74 74),Z3092,Z3092⟩⟩,⟨⟨Z1005,Z4668,(R Z7689 u89 89),Z1005⟩,⟨(R Z1812 u115 115),Z5353,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2361 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3254 119),(R (R Z7045 u10 10) u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3553,(R (R (R Z7246 u10 10) u74 74) u89 89),(R Z298 u66 66)⟩,⟨Z1309,Z4952,Z1309,Z1309⟩,⟨Z1981,Z5733,Z1981,Z1981⟩,⟨(R (R Z2675 u114 114) u115 115),Z6636,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R Z562 u67 67),Z3758,Z7360,(R Z562 u67 67)⟩,⟨Z1478,Z5057,Z1478,Z1478⟩,⟨Z2141,Z5956,Z2141,Z2141⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6793 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z4052,(R (R Z7519 u82 82) u89 89),Z739⟩,⟨(R u32 Z1633 32),Z5198,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2280 112),(R (R Z6193 u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3126 u57 57),Z6943,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z1040,Z4751,(R Z7711 u89 89),Z1040⟩,⟨Z1845,Z5386,Z1845,Z1845⟩,⟨(R u48 Z2402 48),(R Z6389 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3324,(R Z7085 u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3427,(R (R Z7180 u10 10) u74 74),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1137,Z4904,Z7754,Z1137⟩,⟨Z1885,Z5498,Z1885,Z1885⟩,⟨(R u48 Z2456 48),(R Z6500 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3617,(R (R Z7269 u10 10) u74 74),(R Z352 u67 67)⟩,⟨Z1375,Z4985,Z1375,Z1375⟩,⟨(R u119 Z2020 119),Z5786,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2776,(R (R Z6714 u10 10) u74 74),Z2776,Z2776⟩⟩,⟨⟨Z634,Z3828,(R Z7404 u82 82),Z634⟩,⟨(R u32 Z1530 32),Z5096,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2199,Z6029,Z2199,Z2199⟩,⟨Z3026,Z6841,Z3026,Z3026⟩⟩,⟨⟨Z775,Z4204,(R Z7543 u82 82),Z775⟩,⟨(R u96 Z1655 96),Z5260,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2319,(R Z6240 u82 82),Z2319,Z2319⟩,⟨Z3166,(R Z6984 u89 89),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3455,(R (R Z7201 u10 10) u74 74),(R (R Z191 u66 66) u67 67)⟩,⟨Z1191,Z4924,Z1191,Z1191⟩,⟨Z1932,Z5649,Z1932,Z1932⟩,⟨(R u112 Z2475 112),Z6558,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z403,Z3661,(R Z7293 u82 82),Z403⟩,⟨(R Z1410 u89 89),Z5006,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2065 112),Z5847,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,(R (R Z6748 u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨Z660,Z3861,Z7458,Z660⟩,⟨Z1572,Z5141,Z1572,Z1572⟩,⟨Z2230,Z6074,Z2230,Z2230⟩,⟨Z3054,Z6895,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4492,(R Z7579 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1760 u66 66),Z5298,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2343,(R Z6308 u89 89),Z2343,Z2343⟩,⟨Z3211,Z7013,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z263,Z3510,(R (R Z7220 u10 10) u74 74),Z263⟩,⟨(R u96 Z1238 96),Z4940,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1966,Z5700,Z1966,Z1966⟩,⟨Z2645,Z6596,Z2645,Z2645⟩⟩,⟨⟨Z539,Z3704,Z7325,Z539⟩,⟨(R u96 Z1446 96),Z5031,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2116,Z5871,Z2116,Z2116⟩,⟨(R u113 Z2927 113),Z6766,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z706,Z3879,(R Z7493 u82 82),Z706⟩,⟨(R u96 Z1604 96),Z5182,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2249 48),Z6162,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,Z6917,Z3104,Z3104⟩⟩,⟨⟨Z1015,Z4716,(R Z7694 u89 89),Z1015⟩,⟨Z1818,Z5362,Z1818,Z1818⟩,⟨(R u112 Z2375 112),(R Z6364 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,(R (R Z7050 u10 10) u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z309,Z3560,(R (R Z7250 u10 10) u74 74),Z309⟩,⟨Z1316,Z4965,Z1316,Z1316⟩,⟨Z1992,Z5740,Z1992,Z1992⟩,⟨(R Z2680 u114 114),Z6652,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z586 u10 10),Z3762,Z7367,(R Z586 u10 10)⟩,⟨Z1489,Z5061,Z1489,Z1489⟩,⟨(R Z2159 u10 10),(R Z5976 u82 82),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2985,(R Z6799 u82 82),Z2985,Z2985⟩⟩,⟨⟨Z743,Z4072,(R Z7523 u82 82),Z743⟩,⟨(R u32 Z1638 32),Z5211,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2287 112),(R (R Z6198 u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3131 u57 57),(R (R Z6948 u82 82) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u85 Z1082 85),Z4768,(R Z7732 u89 89),(R u85 Z1082 85)⟩,⟨Z1852,Z5405,Z1852,Z1852⟩,⟨(R u48 Z2406 48),(R Z6400 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,Z7099,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3434,(R (R Z7186 u10 10) u74 74),(R u2 Z153 2)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4909,Z7773,(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5508,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u48 Z2461 48),(R Z6516 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z360,Z3632,(R (R Z7273 u10 10) u74 74),Z360⟩,⟨Z1383,Z4991,Z1383,Z1383⟩,⟨(R u48 Z2032 48),Z5806,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6718,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z645,Z3832,(R Z7435 u89 89),Z645⟩,⟨(R u32 Z1534 32),Z5103,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2204,(R (R Z6036 u10 10) u74 74),Z2204,Z2204⟩,⟨Z3032,Z6848,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4236,(R Z7547 u82 82),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5264,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2330,Z6264,Z2330,Z2330⟩,⟨Z3179,Z6993,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3465,(R (R (R Z7206 u10 10) u74 74) u82 82),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u32 Z1203 32),Z4928,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1948,Z5661,Z1948,Z1948⟩,⟨(R u112 Z2479 112),Z6568,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3668,(R Z7307 u82 82),(R u65 Z447 65)⟩,⟨(R u32 Z1414 32),Z5011,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2073 112),Z5858,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2862 u55 55),(R (R (R Z6753 u10 10) u74 74) u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z668,Z3866,Z7469,Z668⟩,⟨(R u32 Z1576 32),Z5145,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2234,Z6084,Z2234,Z2234⟩,⟨Z3075,(R (R (R Z6903 u10 10) u74 74) u82 82),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4556,Z7592,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨Z2347,Z6320,Z2347,Z2347⟩,⟨(R Z3233 u55 55),Z7021,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z283,Z3528,(R (R Z7225 u10 10) u74 74),Z283⟩,⟨(R u96 Z1245 96),Z4944,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1970,Z5705,Z1970,Z1970⟩,⟨(R (R Z2649 u50 50) u51 51),Z6608,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z545,Z3715,(R Z7345 u89 89),Z545⟩,⟨(R u96 Z1456 96),Z5036,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2130,Z5883,Z2130,Z2130⟩,⟨(R Z2942 u89 89),(R Z6782 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z720 u74 74),Z3883,(R Z7499 u82 82),(R Z720 u74 74)⟩,⟨(R u96 Z1608 96),Z5186,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2259 48),(R (R Z6176 u10 10) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z6924,Z3109,Z3109⟩⟩,⟨⟨Z1024,Z4734,(R Z7698 u89 89),Z1024⟩,⟨Z1824,Z5370,Z1824,Z1824⟩,⟨(R u112 Z2385 112),(R Z6372 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7061,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3572,(R (R Z7255 u10 10) u74 74),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4969,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2002 u55 55),Z5746,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2734,Z6672,Z2734,Z2734⟩⟩,⟨⟨Z599,Z3767,Z7374,Z599⟩,⟨(R u85 Z1501 85),Z5065,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2170,Z5991,Z2170,Z2170⟩,⟨(R Z2996 u114 114),(R Z6807 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z761,Z4092,(R Z7528 u82 82),Z761⟩,⟨(R u96 Z1643 96),Z5224,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2305,(R (R Z6206 u10 10) u74 74),Z2305,Z2305⟩,⟨Z3144,(R Z6952 u82 82),Z3144,Z3144⟩⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z4777,Z7739,(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1857,Z5414,Z1857,Z1857⟩,⟨(R u48 Z2410 48),Z6418,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,Z7134,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3393,Z7165,(R u65 Z30 65)⟩,⟨(R Z1119 u21 21),Z4848,Z7746,(R Z1119 u21 21)⟩,⟨Z1864,Z5472,Z1864,Z1864⟩,⟨(R u112 Z2431 112),Z6432,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z335,Z3591,(R (R Z7260 u10 10) u74 74),Z335⟩,⟨(R (R Z1359 u74 74) u82 82),Z4974,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u119 Z2013 119),Z5751,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2750,Z6686,Z2750,Z2750⟩⟩,⟨⟨(R Z614 u74 74),Z3793,Z7390,(R Z614 u74 74)⟩,⟨(R u85 Z1512 85),Z5070,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2185 u74 74),Z6006,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3006,(R Z6829 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z767,Z4148,(R Z7534 u82 82),Z767⟩,⟨(R u96 Z1648 96),Z5242,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2310,(R (R Z6216 u10 10) u74 74),Z2310,Z2310⟩,⟨(R Z3155 u117 117),(R Z6958 u82 82),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z184,Z3445,(R (R Z7192 u10 10) u74 74),Z184⟩,⟨(R u119 Z1181 119),Z4915,Z7795,(R u119 Z1181 119)⟩,⟨(R Z1920 u117 117),Z5595,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u48 Z2467 48),Z6540,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z379,Z3649,(R (R Z7280 u10 10) u74 74),Z379⟩,⟨Z1403,Z4996,Z1403,Z1403⟩,⟨(R u48 Z2045 48),Z5814,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2823 119),Z6729,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z651,Z3854,(R Z7442 u89 89),Z651⟩,⟨(R u96 Z1549 96),Z5127,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2217,(R Z6046 u82 82),Z2217,Z2217⟩,⟨Z3044,Z6873,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4424,(R Z7555 u82 82),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5272,Z1723,Z1723⟩,⟨Z2335,Z6282,Z2335,Z2335⟩,⟨Z3189,Z6999,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3498,(R (R (R Z7212 u10 10) u74 74) u82 82),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u32 Z1218 32),Z4933,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1956,Z5679,Z1956,Z1956⟩,⟨(R u112 Z2484 112),Z6576,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z519,Z3680,(R Z7313 u82 82),Z519⟩,⟨(R u32 Z1426 32),Z5017,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5864,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2870 119),(R (R Z6758 u10 10) u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z680,Z3872,Z7478,Z680⟩,⟨(R u32 Z1581 32),Z5160,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2239,(R Z6113 u82 82),Z2239,Z2239⟩,⟨Z3082,(R (R Z6909 u10 10) u74 74),Z3082,Z3082⟩⟩,⟨⟨Z993,Z4644,Z7616,Z993⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5336,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2352 48),Z6344,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3251 119),(R (R (R Z7042 u10 10) u74 74) u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3536,(R (R (R Z7241 u10 10) u74 74) u89 89),(R Z294 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4949,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨Z2672,Z6626,Z2672,Z2672⟩⟩,⟨⟨Z557,Z3733,Z7354,Z557⟩,⟨Z1472,Z5053,Z1472,Z1472⟩,⟨Z2136,Z5946,Z2136,Z2136⟩,⟨Z2965,Z6790,Z2965,Z2965⟩⟩,⟨⟨Z736,Z3984,(R (R Z7515 u82 82) u89 89),Z736⟩,⟨(R u32 Z1630 32),Z5195,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2274 112),(R (R Z6184 u10 10) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3120,Z6938,Z3120,Z3120⟩⟩,⟨⟨(R Z1037 u82 82),Z4748,(R Z7705 u89 89),(R Z1037 u82 82)⟩,⟨Z1840,Z5379,Z1840,Z1840⟩,⟨(R u112 Z2390 112),(R Z6377 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,Z7080,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3399,(R (R (R Z7177 u10 10) u74 74) u89 89),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u85 Z1129 85),Z4893,Z7751,(R u85 Z1129 85)⟩,⟨Z1870,Z5488,Z1870,Z1870⟩,⟨(R u112 Z2435 112),Z6445,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3614,(R (R Z7265 u10 10) u74 74),(R Z348 u67 67)⟩,⟨Z1371,Z4979,Z1371,Z1371⟩,⟨(R u119 Z2017 119),Z5776,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2757 u50 50),Z6708,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z621,Z3813,(R Z7401 u82 82),Z621⟩,⟨(R u32 Z1521 32),Z5078,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6833 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z772,Z4168,(R Z7539 u82 82),Z772⟩,⟨(R u96 Z1652 96),Z5257,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2314,(R (R Z6228 u10 10) u74 74),Z2314,Z2314⟩,⟨Z3163,Z6970,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3451,(R (R Z7196 u10 10) u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨(R u85 Z1188 85),Z4921,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1927,Z5624,Z1927,Z1927⟩,⟨(R u112 Z2472 112),Z6549,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z391,Z3656,(R (R Z7286 u10 10) u74 74),Z391⟩,⟨(R Z1407 u89 89),Z5001,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2058 112),Z5837,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6734 u82 82),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z656,Z3858,Z7452,Z656⟩,⟨(R u96 Z1559 96),Z5138,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2226,Z6062,Z2226,Z2226⟩,⟨(R Z3050 u115 115),(R (R Z6884 u10 10) u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z936,Z4460,(R Z7565 u82 82),Z936⟩,⟨(R (R Z1733 u33 33) u50 50),Z5293,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2340,(R Z6296 u82 82),Z2340,Z2340⟩,⟨Z3207,Z7007,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3505,(R (R Z7217 u10 10) u74 74),(R u2 Z259 2)⟩,⟨(R u96 Z1232 96),Z4937,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1960,Z5695,Z1960,Z1960⟩,⟨(R u113 Z2518 113),Z6582,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3699,(R Z7319 u82 82),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5028,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2110,Z5868,Z2110,Z2110⟩,⟨Z2892,(R (R Z6763 u10 10) u74 74),Z2892,Z2892⟩⟩,⟨⟨Z695,Z3876,(R (R Z7490 u82 82) u89 89),Z695⟩,⟨(R u96 Z1601 96),Z5177,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2243 48),Z6150,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3093,(R (R Z6914 u10 10) u74 74),Z3093,Z3093⟩⟩,⟨⟨Z1008,Z4688,(R Z7690 u89 89),Z1008⟩,⟨(R (R Z1814 u67 67) u115 115),Z5357,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2362 48),(R Z6361 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3255 119),(R (R Z7046 u10 10) u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3555,(R (R (R Z7247 u10 10) u74 74) u89 89),(R Z299 u66 66)⟩,⟨Z1311,Z4956,Z1311,Z1311⟩,⟨Z1984,Z5734,Z1984,Z1984⟩,⟨(R (R Z2676 u114 114) u115 115),Z6644,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R Z563 u67 67),Z3759,Z7361,(R Z563 u67 67)⟩,⟨Z1479,Z5058,Z1479,Z1479⟩,⟨Z2142,(R (R Z5962 u10 10) u74 74),Z2142,Z2142⟩,⟨Z2978,(R (R Z6795 u82 82) u89 89),Z2978,Z2978⟩⟩,⟨⟨Z740,Z4056,(R (R Z7520 u82 82) u89 89),Z740⟩,⟨(R u32 Z1634 32),Z5201,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2281 112),(R (R Z6194 u10 10) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3127 u57 57),Z6944,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z1041 u82 82),Z4757,(R Z7716 u89 89),(R Z1041 u82 82)⟩,⟨Z1846,Z5387,Z1846,Z1846⟩,⟨(R u48 Z2403 48),(R Z6396 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R Z7086 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3428,(R (R Z7181 u10 10) u74 74),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1141,Z4905,Z7761,Z1141⟩,⟨(R Z1892 u33 33),Z5499,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u48 Z2457 48),(R Z6504 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z353,Z3618,(R (R Z7270 u10 10) u74 74),Z353⟩,⟨Z1376,Z4986,Z1376,Z1376⟩,⟨(R u119 Z2022 119),Z5787,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2780,Z6715,Z2780,Z2780⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3829,(R Z7406 u82 82),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5097,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2201,Z6031,Z2201,Z2201⟩,⟨Z3028,Z6843,Z3028,Z3028⟩⟩,⟨⟨Z777,Z4212,(R Z7544 u82 82),Z777⟩,⟨(R u96 Z1656 96),Z5261,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2326,Z6244,Z2326,Z2326⟩,⟨Z3167,(R Z6985 u89 89),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3456,(R (R (R Z7202 u10 10) u74 74) u82 82),(R Z193 u66 66)⟩,⟨(R u119 Z1192 119),Z4925,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1934,Z5652,Z1934,Z1934⟩,⟨(R u112 Z2476 112),Z6560,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z404,Z3663,(R Z7296 u89 89),Z404⟩,⟨Z1411,Z5007,Z1411,Z1411⟩,⟨(R u112 Z2067 112),Z5849,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2853,(R (R Z6749 u10 10) u74 74),Z2853,Z2853⟩⟩,⟨⟨Z665,Z3862,Z7459,Z665⟩,⟨(R u32 Z1573 32),Z5142,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2231,Z6076,Z2231,Z2231⟩,⟨Z3055,Z6899,Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4496,(R Z7581 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5303,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2344,Z6312,Z2344,Z2344⟩,⟨Z3223,Z7014,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z267,Z3512,(R (R Z7221 u10 10) u74 74),Z267⟩,⟨(R u96 Z1241 96),Z4941,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1967,Z5702,Z1967,Z1967⟩,⟨Z2646,Z6600,Z2646,Z2646⟩⟩,⟨⟨Z541,Z3706,Z7327,Z541⟩,⟨(R u96 Z1450 96),Z5033,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2119,Z5872,Z2119,Z2119⟩,⟨(R u113 Z2930 113),Z6777,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z707,Z3880,(R Z7494 u82 82),Z707⟩,⟨(R u96 Z1605 96),Z5183,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2253 48),Z6166,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,(R Z6918 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z1021,Z4720,(R Z7695 u89 89),Z1021⟩,⟨Z1820,Z5363,Z1820,Z1820⟩,⟨(R u112 Z2376 112),(R Z6366 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7051 u10 10) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z310,Z3561,(R (R Z7251 u10 10) u74 74),Z310⟩,⟨(R Z1328 u10 10),Z4966,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z1995,Z5743,Z1995,Z1995⟩,⟨(R u49 Z2686 49),Z6656,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z588 u10 10),Z3763,Z7368,(R Z588 u10 10)⟩,⟨(R Z1490 u21 21),Z5062,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2162 u10 10),Z5980,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2988,(R Z6801 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z747,Z4076,(R Z7524 u82 82),Z747⟩,⟨(R u32 Z1639 32),Z5215,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2295,(R (R Z6200 u10 10) u74 74),Z2295,Z2295⟩,⟨Z3132,(R Z6949 u82 82),Z3132,Z3132⟩⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z4769,Z7733,(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1853,Z5410,Z1853,Z1853⟩,⟨(R u48 Z2407 48),(R Z6408 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R Z7118 u89 89),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z3436,(R (R Z7187 u10 10) u74 74),(R u2 Z154 2)⟩,⟨(R Z1173 u55 55),Z4910,Z7774,(R Z1173 u55 55)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5537,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u48 Z2462 48),(R Z6524 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z366,Z3642,(R (R Z7275 u10 10) u74 74),Z366⟩,⟨Z1385,Z4992,Z1385,Z1385⟩,⟨(R u48 Z2035 48),Z5807,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6720 u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z646,Z3842,(R Z7437 u89 89),Z646⟩,⟨(R u32 Z1535 32),Z5104,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2205,Z6040,Z2205,Z2205⟩,⟨Z3035,Z6849,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4292,(R Z7549 u82 82),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5265,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2331,Z6268,Z2331,Z2331⟩,⟨Z3180,Z6994,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3467,(R (R (R Z7207 u10 10) u74 74) u82 82),(R u65 Z227 65)⟩,⟨(R u32 Z1206 32),Z4929,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1950,Z5668,Z1950,Z1950⟩,⟨(R u112 Z2480 112),Z6569,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3670,(R (R Z7309 u82 82) u89 89),(R u65 Z450 65)⟩,⟨(R u32 Z1419 32),Z5013,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2074 112),Z5859,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2864 u55 55),(R (R Z6754 u10 10) u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z669,Z3868,Z7471,Z669⟩,⟨(R u32 Z1577 32),Z5146,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2235,Z6090,Z2235,Z2235⟩,⟨Z3077,(R (R Z6904 u10 10) u74 74),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4572,Z7594,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1770,Z5308,Z1770,Z1770⟩,⟨Z2348,Z6324,Z2348,Z2348⟩,⟨Z3234,(R (R Z7037 u10 10) u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z287,Z3530,(R (R Z7226 u10 10) u74 74),Z287⟩,⟨(R u96 Z1247 96),Z4945,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1971,Z5706,Z1971,Z1971⟩,⟨(R (R Z2650 u50 50) u51 51),Z6609,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z548,Z3716,(R Z7346 u89 89),Z548⟩,⟨(R u96 Z1457 96),Z5044,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2131,Z5914,Z2131,Z2131⟩,⟨Z2946,Z6784,Z2946,Z2946⟩⟩,⟨⟨Z721,Z3884,(R Z7500 u82 82),Z721⟩,⟨Z1624,Z5188,Z1624,Z1624⟩,⟨(R u48 Z2260 48),(R (R (R Z6177 u10 10) u74 74) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3113,Z6931,Z3113,Z3113⟩⟩,⟨⟨Z1025,Z4735,(R Z7700 u89 89),Z1025⟩,⟨Z1826,Z5371,Z1826,Z1826⟩,⟨(R u112 Z2386 112),(R Z6373 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7063,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3575,(R (R Z7256 u10 10) u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4970,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2004,Z5747,Z2004,Z2004⟩,⟨Z2736,Z6678,Z2736,Z2736⟩⟩,⟨⟨Z600,Z3769,Z7375,Z600⟩,⟨Z1502,Z5066,Z1502,Z1502⟩,⟨Z2176,Z5992,Z2176,Z2176⟩,⟨(R Z2997 u114 114),Z6808,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z762,Z4100,(R Z7529 u82 82),Z762⟩,⟨(R u96 Z1644 96),Z5225,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2306,(R (R Z6208 u10 10) u74 74),Z2306,Z2306⟩,⟨Z3147,(R Z6953 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z4779,Z7740,(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1858,Z5415,Z1858,Z1858⟩,⟨(R u48 Z2411 48),Z6420,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,Z7136,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3394,(R (R Z7173 u10 10) u74 74),(R u65 Z32 65)⟩,⟨Z1121,Z4854,Z7747,Z1121⟩,⟨Z1865,Z5478,Z1865,Z1865⟩,⟨(R u112 Z2432 112),Z6437,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z336,Z3594,(R (R Z7262 u10 10) u74 74),Z336⟩,⟨Z1360,Z4976,Z1360,Z1360⟩,⟨Z2014,Z5752,Z2014,Z2014⟩,⟨Z2754,Z6688,Z2754,Z2754⟩⟩,⟨⟨Z616,Z3794,Z7397,Z616⟩,⟨(R Z1515 u89 89),Z5071,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2186 u74 74),Z6008,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3009,(R Z6830 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z768,Z4152,(R Z7536 u82 82),Z768⟩,⟨(R u96 Z1649 96),Z5247,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2311,(R (R Z6221 u10 10) u74 74),Z2311,Z2311⟩,⟨(R Z3156 u117 117),Z6961,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z185,Z3446,(R (R Z7193 u10 10) u74 74),Z185⟩,⟨(R u85 Z1185 85),Z4916,Z7821,(R u85 Z1185 85)⟩,⟨(R Z1922 u117 117),Z5597,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u48 Z2468 48),Z6544,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z380,Z3651,(R (R Z7281 u10 10) u74 74),Z380⟩,⟨Z1404,Z4997,Z1404,Z1404⟩,⟨(R u48 Z2047 48),Z5815,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2833 119),Z6730,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z652,Z3855,(R Z7443 u89 89),Z652⟩,⟨(R u96 Z1556 96),Z5133,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2223,(R Z6048 u82 82),Z2223,Z2223⟩,⟨(R Z3046 u115 115),Z6876,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z894,Z4444,(R Z7556 u82 82),Z894⟩,⟨(R u2 Z1725 2),Z5276,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨Z3190,Z7000,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3500,(R (R (R Z7213 u10 10) u74 74) u82 82),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z4934,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1957,Z5690,Z1957,Z1957⟩,⟨(R u112 Z2485 112),Z6577,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z522,Z3684,(R Z7314 u82 82),Z522⟩,⟨(R u32 Z1430 32),Z5018,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5865,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2872 119),(R (R Z6759 u10 10) u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z692 u10 10),Z3873,Z7480,(R Z692 u10 10)⟩,⟨(R u32 Z1582 32),Z5164,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2240,Z6120,Z2240,Z2240⟩,⟨Z3087,(R (R Z6910 u10 10) u74 74),Z3087,Z3087⟩⟩,⟨⟨Z996,Z4660,Z7626,Z996⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5342,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2359 48),Z6348,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u119 Z3252 119),(R (R Z7043 u10 10) u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3540,(R (R (R Z7242 u10 10) u74 74) u89 89),(R Z295 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4950,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1976,Z5724,Z1976,Z1976⟩,⟨Z2673,Z6628,Z2673,Z2673⟩⟩,⟨⟨(R Z559 u67 67),Z3735,Z7355,(R Z559 u67 67)⟩,⟨Z1473,Z5055,Z1473,Z1473⟩,⟨Z2138,Z5950,Z2138,Z2138⟩,⟨(R (R Z2968 u50 50) u57 57),Z6791,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z737,Z4024,(R (R Z7516 u82 82) u89 89),Z737⟩,⟨(R u32 Z1631 32),Z5196,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,Z6939,Z3121,Z3121⟩⟩,⟨⟨(R Z1038 u82 82),Z4749,(R Z7707 u89 89),(R Z1038 u82 82)⟩,⟨Z1843,Z5380,Z1843,Z1843⟩,⟨Z2399,(R Z6380 u82 82),Z2399,Z2399⟩,⟨Z3320,(R Z7082 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3424,(R (R Z7178 u10 10) u74 74),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u85 Z1130 85),Z4900,Z7752,(R u85 Z1130 85)⟩,⟨Z1871,Z5493,Z1871,Z1871⟩,⟨(R u112 Z2436 112),Z6448,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3615,(R (R Z7266 u10 10) u74 74),(R Z349 u67 67)⟩,⟨Z1373,Z4981,Z1373,Z1373⟩,⟨Z2018,Z5784,Z2018,Z2018⟩,⟨Z2774,Z6712,Z2774,Z2774⟩⟩,⟨⟨Z622,Z3823,(R Z7402 u82 82),Z622⟩,⟨(R u32 Z1522 32),Z5083,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2191,Z6026,Z2191,Z2191⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6837 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z773,Z4172,(R Z7540 u82 82),Z773⟩,⟨(R u96 Z1653 96),Z5258,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2315,(R (R Z6230 u10 10) u74 74),Z2315,Z2315⟩,⟨Z3164,(R Z6982 u89 89),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3452,(R (R Z7199 u10 10) u74 74),(R (R Z189 u66 66) u67 67)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4922,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1930,Z5643,Z1930,Z1930⟩,⟨(R u112 Z2473 112),Z6552,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z392,Z3658,(R (R Z7291 u10 10) u74 74),Z392⟩,⟨(R Z1408 u89 89),Z5002,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2061 112),Z5839,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6738,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z657,Z3859,Z7454,Z657⟩,⟨(R u96 Z1560 96),Z5139,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2228,Z6064,Z2228,Z2228⟩,⟨(R Z3051 u115 115),Z6886,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z941,Z4464,(R Z7566 u82 82),Z941⟩,⟨Z1749,Z5295,Z1749,Z1749⟩,⟨Z2341,Z6298,Z2341,Z2341⟩,⟨Z3208,Z7009,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z261,Z3506,(R (R Z7218 u10 10) u74 74),Z261⟩,⟨(R u96 Z1235 96),Z4938,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1962,Z5696,Z1962,Z1962⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z6584,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3701,Z7322,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5029,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2113,Z5869,Z2113,Z2113⟩,⟨(R u113 Z2921 113),Z6764,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z697 u10 10),Z3877,(R Z7491 u82 82),(R Z697 u10 10)⟩,⟨(R u96 Z1602 96),Z5178,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2247 48),Z6158,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R (R Z6915 u10 10) u74 74),Z3101,Z3101⟩⟩,⟨⟨Z1010,Z4708,(R Z7691 u89 89),Z1010⟩,⟨(R (R Z1815 u67 67) u115 115),Z5359,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2363 48),(R Z6362 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3256,(R (R Z7047 u10 10) u74 74),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z300,Z3557,(R (R Z7248 u10 10) u74 74),Z300⟩,⟨Z1312,Z4958,Z1312,Z1312⟩,⟨Z1988,Z5738,Z1988,Z1988⟩,⟨(R (R Z2677 u114 114) u115 115),Z6648,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z3760,Z7362,(R Z564 u67 67)⟩,⟨Z1482,Z5059,Z1482,Z1482⟩,⟨Z2144,Z5968,Z2144,Z2144⟩,⟨Z2979,(R Z6797 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z741,Z4060,(R (R Z7521 u82 82) u89 89),Z741⟩,⟨(R u32 Z1636 32),Z5203,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2285 112),(R (R Z6196 u10 10) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3128 u57 57),Z6945,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u85 Z1070 85),Z4763,(R Z7717 u89 89),(R u85 Z1070 85)⟩,⟨Z1847,Z5389,Z1847,Z1847⟩,⟨(R u48 Z2404 48),(R Z6397 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3328,(R Z7087 u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3430,(R (R Z7182 u10 10) u74 74),Z141⟩,⟨(R Z1147 u82 82),Z4907,Z7766,(R Z1147 u82 82)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5505,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u48 Z2458 48),(R Z6508 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z356,Z3619,(R (R Z7271 u10 10) u74 74),Z356⟩,⟨Z1379,Z4988,Z1379,Z1379⟩,⟨(R u119 Z2023 119),Z5788,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6716,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3830,(R Z7409 u82 82),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5100,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2202,(R (R Z6034 u10 10) u74 74),Z2202,Z2202⟩,⟨Z3029,Z6845,Z3029,Z3029⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4216,(R Z7545 u82 82),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5262,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2327,(R Z6252 u89 89),Z2327,Z2327⟩,⟨Z3175,(R Z6991 u89 89),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3460,(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),(R u65 Z221 65)⟩,⟨(R u119 Z1193 119),Z4926,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1943,Z5658,Z1943,Z1943⟩,⟨(R u112 Z2477 112),Z6561,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z405,Z3665,Z7298,Z405⟩,⟨(R Z1412 u89 89),Z5009,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2070 112),Z5853,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2856,(R (R (R Z6750 u10 10) u74 74) u82 82),Z2856,Z2856⟩⟩,⟨⟨Z666,Z3863,Z7460,Z666⟩,⟨(R u32 Z1574 32),Z5143,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2232,Z6080,Z2232,Z2232⟩,⟨Z3056,(R (R Z6901 u10 10) u74 74),Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4512,Z7590,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5304,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2345,Z6316,Z2345,Z2345⟩,⟨Z3224,Z7015,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z277,Z3514,(R (R Z7222 u10 10) u74 74),Z277⟩,⟨(R u96 Z1242 96),Z4942,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1968,Z5703,Z1968,Z1968⟩,⟨Z2647,Z6604,Z2647,Z2647⟩⟩,⟨⟨Z542,Z3708,(R Z7343 u89 89),Z542⟩,⟨(R u96 Z1451 96),Z5034,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2121,Z5875,Z2121,Z2121⟩,⟨(R u113 Z2933 113),Z6778,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z718 u74 74),Z3881,(R Z7496 u82 82),(R Z718 u74 74)⟩,⟨(R u96 Z1606 96),Z5184,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2254 48),(R (R Z6172 u10 10) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3107,Z6919,Z3107,Z3107⟩⟩,⟨⟨Z1022,Z4732,(R Z7696 u89 89),Z1022⟩,⟨Z1821,Z5368,Z1821,Z1821⟩,⟨(R u112 Z2377 112),(R Z6369 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7052 u10 10) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z320,Z3564,(R (R Z7252 u10 10) u74 74),Z320⟩,⟨(R Z1330 u10 10),Z4967,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z1999,Z5744,Z1999,Z1999⟩,⟨(R u49 Z2687 49),Z6668,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z590,Z3764,Z7370,Z590⟩,⟨(R Z1491 u21 21),Z5063,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2164,Z5989,Z2164,Z2164⟩,⟨(R Z2993 u114 114),(R Z6803 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z748,Z4084,(R Z7525 u82 82),Z748⟩,⟨(R u32 Z1640 32),Z5217,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2300,(R (R Z6202 u10 10) u74 74),Z2300,Z2300⟩,⟨Z3138,(R Z6950 u82 82),Z3138,Z3138⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4771,Z7734,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1854,Z5411,Z1854,Z1854⟩,⟨(R u48 Z2408 48),Z6412,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z7123 u89 89),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3437,(R (R (R Z7188 u10 10) u74 74) u82 82),Z158⟩,⟨(R u85 Z1175 85),Z4911,Z7780,(R u85 Z1175 85)⟩,⟨Z1899,Z5540,Z1899,Z1899⟩,⟨(R u48 Z2463 48),(R Z6528 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z372,Z3644,(R (R Z7276 u10 10) u74 74),Z372⟩,⟨Z1394,Z4993,Z1394,Z1394⟩,⟨(R u48 Z2039 48),Z5810,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2786 u114 114),Z6723,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z647,Z3847,(R Z7438 u89 89),Z647⟩,⟨(R u96 Z1546 96),Z5110,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2208,Z6042,Z2208,Z2208⟩,⟨Z3037,Z6857,Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4296,(R Z7550 u82 82),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5266,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2332,Z6272,Z2332,Z2332⟩,⟨Z3181,Z6995,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3488,(R (R (R Z7208 u10 10) u74 74) u82 82),(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),Z4930,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1951,Z5669,Z1951,Z1951⟩,⟨(R u112 Z2481 112),Z6570,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3672,(R Z7310 u82 82),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1420 32),Z5014,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2076 112),Z5860,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2865 u55 55),(R (R Z6755 u10 10) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z670,Z3869,Z7472,Z670⟩,⟨(R u32 Z1578 32),Z5147,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2236,Z6096,Z2236,Z2236⟩,⟨Z3078,(R (R (R Z6906 u10 10) u74 74) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4584,Z7595,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5309,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2349 48),Z6328,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3235 u55 55),(R (R Z7038 u10 10) u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z288,Z3531,(R (R (R Z7238 u10 10) u74 74) u89 89),Z288⟩,⟨Z1250,Z4946,Z1250,Z1250⟩,⟨Z1972,Z5707,Z1972,Z1972⟩,⟨(R (R Z2651 u50 50) u51 51),Z6612,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z550,Z3719,(R Z7351 u89 89),Z550⟩,⟨(R u96 Z1458 96),Z5046,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2133,Z5922,Z2133,Z2133⟩,⟨Z2958,Z6786,Z2958,Z2958⟩⟩,⟨⟨(R Z723 u74 74),Z3885,(R (R Z7512 u82 82) u89 89),(R Z723 u74 74)⟩,⟨(R u32 Z1627 32),Z5189,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z6178 u10 10) u74 74) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3114,(R Z6932 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z1034,Z4736,(R Z7702 u89 89),Z1034⟩,⟨Z1828,Z5372,Z1828,Z1828⟩,⟨(R u112 Z2387 112),(R Z6374 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7066,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3578,(R (R Z7257 u10 10) u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4971,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u119 Z2006 119),Z5748,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2738,Z6680,Z2738,Z2738⟩⟩,⟨⟨Z611,Z3771,Z7378,Z611⟩,⟨(R u85 Z1506 85),Z5067,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2179,Z5994,Z2179,Z2179⟩,⟨(R Z2998 u114 114),Z6810,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z763,Z4104,(R Z7530 u82 82),Z763⟩,⟨(R u96 Z1645 96),Z5230,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2307,(R (R Z6209 u10 10) u74 74),Z2307,Z2307⟩,⟨Z3150,(R Z6954 u82 82),Z3150,Z3150⟩⟩,⟨⟨Z1095,Z4783,Z7741,Z1095⟩,⟨Z1859,Z5416,Z1859,Z1859⟩,⟨(R u112 Z2428 112),Z6422,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3388,Z7137,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3395,(R (R (R Z7174 u10 10) u74 74) u82 82),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u85 Z1124 85),Z4875,Z7748,(R u85 Z1124 85)⟩,⟨Z1866,Z5480,Z1866,Z1866⟩,⟨(R u112 Z2433 112),Z6440,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z346,Z3596,(R (R Z7263 u10 10) u74 74),Z346⟩,⟨Z1362,Z4977,Z1362,Z1362⟩,⟨(R u119 Z2015 119),Z5760,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2755 u50 50),Z6702,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z617 u74 74),Z3800,(R Z7398 u82 82),(R Z617 u74 74)⟩,⟨Z1519,Z5072,Z1519,Z1519⟩,⟨(R Z2187 u74 74),Z6012,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3018,(R Z6831 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z770,Z4160,(R Z7537 u82 82),Z770⟩,⟨(R u96 Z1650 96),Z5253,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2312,(R (R Z6224 u10 10) u74 74),Z2312,Z2312⟩,⟨(R Z3157 u117 117),Z6966,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z186,Z3447,(R (R Z7194 u10 10) u74 74),Z186⟩,⟨(R u85 Z1186 85),Z4918,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1923 u117 117),Z5603,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u48 Z2469 48),Z6546,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z385,Z3653,(R (R Z7284 u10 10) u74 74),Z385⟩,⟨Z1405,Z4999,Z1405,Z1405⟩,⟨(R u48 Z2048 48),Z5816,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z6731 u10 10) u74 74),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z653,Z3856,Z7445,Z653⟩,⟨(R u96 Z1557 96),Z5135,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2224,Z6052,Z2224,Z2224⟩,⟨(R Z3047 u115 115),Z6877,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u2 Z897 2),Z4448,(R Z7559 u82 82),(R u2 Z897 2)⟩,⟨(R u2 Z1727 2),Z5280,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2338,Z6288,Z2338,Z2338⟩,⟨Z3191,Z7001,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3501,(R (R (R Z7214 u10 10) u74 74) u82 82),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1221 32),Z4935,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1958,Z5692,Z1958,Z1958⟩,⟨(R u112 Z2487 112),Z6578,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z531,Z3686,(R Z7315 u82 82),Z531⟩,⟨(R u32 Z1431 32),Z5019,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5866,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2873 119),(R (R Z6761 u10 10) u74 74),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z693 u10 10),Z3874,Z7481,(R Z693 u10 10)⟩,⟨(R u96 Z1599 96),Z5167,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2241,(R Z6128 u89 89),Z2241,Z2241⟩,⟨Z3088,(R (R Z6911 u10 10) u74 74),Z3088,Z3088⟩⟩,⟨⟨Z999,Z4664,(R Z7688 u89 89),Z999⟩,⟨Z1796,Z5349,Z1796,Z1796⟩,⟨(R u48 Z2360 48),(R Z6352 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3253,(R (R Z7044 u10 10) u74 74),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3542,(R (R (R Z7243 u10 10) u74 74) u89 89),(R Z296 u66 66)⟩,⟨Z1307,Z4951,Z1307,Z1307⟩,⟨Z1977,Z5727,Z1977,Z1977⟩,⟨Z2674,Z6632,Z2674,Z2674⟩⟩,⟨⟨(R Z560 u67 67),Z3756,Z7357,(R Z560 u67 67)⟩,⟨Z1476,Z5056,Z1476,Z1476⟩,⟨Z2139,Z5951,Z2139,Z2139⟩,⟨(R (R Z2970 u50 50) u57 57),Z6792,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z738,Z4032,(R (R Z7517 u82 82) u89 89),Z738⟩,⟨(R u32 Z1632 32),Z5197,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3125,Z6940,Z3125,Z3125⟩⟩,⟨⟨(R Z1039 u82 82),Z4750,(R Z7710 u89 89),(R Z1039 u82 82)⟩,⟨Z1844,Z5381,Z1844,Z1844⟩,⟨Z2401,(R Z6381 u82 82),Z2401,Z2401⟩,⟨Z3322,(R (R Z7084 u82 82) u89 89),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3425,(R (R Z7179 u10 10) u74 74),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u85 Z1131 85),Z4903,Z7753,(R u85 Z1131 85)⟩,⟨Z1873,Z5496,Z1873,Z1873⟩,⟨(R u112 Z2437 112),(R Z6496 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3616,(R (R Z7267 u10 10) u74 74),(R Z351 u67 67)⟩,⟨Z1374,Z4983,Z1374,Z1374⟩,⟨(R u119 Z2019 119),Z5785,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2775,Z6713,Z2775,Z2775⟩⟩,⟨⟨Z628,Z3827,(R Z7403 u82 82),Z628⟩,⟨(R u32 Z1523 32),Z5091,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2193,Z6028,Z2193,Z2193⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6838 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z774,Z4184,(R Z7541 u82 82),Z774⟩,⟨(R u96 Z1654 96),Z5259,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2318,(R (R Z6232 u10 10) u74 74),Z2318,Z2318⟩,⟨Z3165,(R Z6983 u89 89),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3454,(R (R Z7200 u10 10) u74 74),(R (R Z190 u66 66) u67 67)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4923,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1931,Z5647,Z1931,Z1931⟩,⟨(R u112 Z2474 112),Z6557,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z401,Z3660,(R (R Z7292 u10 10) u74 74),Z401⟩,⟨(R Z1409 u89 89),Z5004,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2064 112),Z5846,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6740,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z658,Z3860,Z7456,Z658⟩,⟨(R u96 Z1561 96),Z5140,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2229,Z6065,Z2229,Z2229⟩,⟨Z3052,(R Z6887 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4468,(R Z7578 u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1759 u114 114),Z5297,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2342,Z6300,Z2342,Z2342⟩,⟨Z3210,Z7010,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z262,Z3509,(R (R Z7219 u10 10) u74 74),Z262⟩,⟨(R u96 Z1236 96),Z4939,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1963,Z5697,Z1963,Z1963⟩,⟨Z2628,Z6592,Z2628,Z2628⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3703,Z7324,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5030,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2115,Z5870,Z2115,Z2115⟩,⟨(R u113 Z2924 113),(R Z6765 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z705,Z3878,(R Z7492 u82 82),Z705⟩,⟨(R u96 Z1603 96),Z5179,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2248 48),Z6160,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,(R (R Z6916 u10 10) u74 74),Z3103,Z3103⟩⟩,⟨⟨Z1014,Z4712,(R Z7692 u89 89),Z1014⟩,⟨(R (R Z1817 u67 67) u115 115),Z5360,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2364 48),(R Z6363 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3260,(R (R Z7048 u10 10) u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z308,Z3559,(R (R Z7249 u10 10) u74 74),Z308⟩,⟨Z1314,Z4960,Z1314,Z1314⟩,⟨Z1990,Z5739,Z1990,Z1990⟩,⟨(R (R Z2678 u114 114) u115 115),Z6650,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z565,Z3761,Z7363,Z565⟩,⟨Z1485,Z5060,Z1485,Z1485⟩,⟨(R Z2158 u10 10),Z5972,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2984,(R Z6798 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z742,Z4068,(R Z7522 u82 82),Z742⟩,⟨(R u32 Z1637 32),Z5204,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2286 112),(R (R Z6197 u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3130 u57 57),(R Z6946 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u85 Z1071 85),Z4767,(R Z7726 u89 89),(R u85 Z1071 85)⟩,⟨Z1848,Z5404,Z1848,Z1848⟩,⟨(R u48 Z2405 48),(R Z6398 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,(R Z7088 u82 82),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3433,(R (R Z7183 u10 10) u74 74),(R u2 Z152 2)⟩,⟨Z1148,Z4908,Z7769,Z1148⟩,⟨(R (R Z1894 u5 5) u33 33),Z5507,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u48 Z2460 48),(R Z6512 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z359,Z3620,(R (R Z7272 u10 10) u74 74),Z359⟩,⟨Z1380,Z4990,Z1380,Z1380⟩,⟨Z2025,Z5803,Z2025,Z2025⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6717 u82 82),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3831,(R Z7410 u82 82),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5101,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2203,(R (R Z6035 u10 10) u74 74),Z2203,Z2203⟩,⟨Z3031,Z6846,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4228,(R Z7546 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5263,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨Z3176,Z6992,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3462,(R (R (R Z7205 u10 10) u74 74) u82 82),(R u65 Z225 65)⟩,⟨(R u119 Z1194 119),Z4927,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1946,Z5660,Z1946,Z1946⟩,⟨(R u112 Z2478 112),Z6564,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3666,Z7305,(R u65 Z443 65)⟩,⟨Z1413,Z5010,Z1413,Z1413⟩,⟨(R u112 Z2071 112),Z5857,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2861 u55 55),(R (R Z6751 u10 10) u74 74),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z667,Z3864,Z7466,Z667⟩,⟨(R u32 Z1575 32),Z5144,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2233,Z6081,Z2233,Z2233⟩,⟨Z3068,(R (R Z6902 u10 10) u74 74),Z3068,Z3068⟩⟩,⟨⟨Z967,Z4536,Z7591,Z967⟩,⟨(R (R Z1763 u66 66) u114 114),Z5305,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2346,Z6318,Z2346,Z2346⟩,⟨(R Z3232 u55 55),Z7020,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z282,Z3515,(R (R Z7224 u10 10) u74 74),Z282⟩,⟨(R u96 Z1244 96),Z4943,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1969,Z5704,Z1969,Z1969⟩,⟨Z2648,Z6606,Z2648,Z2648⟩⟩,⟨⟨Z544,Z3710,(R Z7344 u89 89),Z544⟩,⟨(R u96 Z1452 96),Z5035,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2125,Z5879,Z2125,Z2125⟩,⟨(R u113 Z2936 113),(R Z6779 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z719 u74 74),Z3882,(R Z7498 u82 82),(R Z719 u74 74)⟩,⟨(R u96 Z1607 96),Z5185,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2255 48),(R (R Z6174 u10 10) u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z6922,Z3108,Z3108⟩⟩,⟨⟨Z1023,Z4733,(R Z7697 u89 89),Z1023⟩,⟨Z1822,Z5369,Z1822,Z1822⟩,⟨(R u112 Z2378 112),(R Z6371 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7057 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3566,(R (R Z7254 u10 10) u74 74),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),Z4968,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2001 u55 55),Z5745,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2698 49),Z6670,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z591 u10 10),Z3765,Z7371,(R Z591 u10 10)⟩,⟨(R u85 Z1500 85),Z5064,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2167,Z5990,Z2167,Z2167⟩,⟨(R Z2994 u114 114),(R Z6805 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z749,Z4088,(R Z7526 u82 82),Z749⟩,⟨(R u32 Z1642 32),Z5221,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2303,(R (R Z6205 u10 10) u74 74),Z2303,Z2303⟩,⟨Z3141,(R Z6951 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z4773,Z7735,(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1856,Z5413,Z1856,Z1856⟩,⟨(R u48 Z2409 48),Z6416,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z7126 u89 89),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3439,(R (R Z7189 u10 10) u74 74),Z159⟩,⟨(R u85 Z1177 85),Z4912,Z7785,(R u85 Z1177 85)⟩,⟨Z1912,Z5541,Z1912,Z1912⟩,⟨(R u48 Z2464 48),Z6534,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z377,Z3645,(R (R Z7277 u10 10) u74 74),Z377⟩,⟨Z1395,Z4994,Z1395,Z1395⟩,⟨(R u48 Z2041 48),Z5811,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2821 119),Z6725,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z648,Z3848,(R Z7439 u89 89),Z648⟩,⟨(R u96 Z1547 96),Z5116,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2209,Z6044,Z2209,Z2209⟩,⟨Z3038,Z6860,Z3038,Z3038⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4352,(R Z7551 u82 82),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5267,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2333,Z6274,Z2333,Z2333⟩,⟨Z3182,Z6996,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3489,(R (R (R Z7209 u10 10) u74 74) u82 82),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1210 32),Z4931,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1954,Z5671,Z1954,Z1954⟩,⟨(R u112 Z2482 112),Z6572,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z512,Z3675,(R Z7311 u82 82),Z512⟩,⟨(R u32 Z1424 32),Z5015,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨Z2866,(R (R Z6756 u10 10) u74 74),Z2866,Z2866⟩⟩,⟨⟨Z671,Z3870,Z7474,Z671⟩,⟨(R u32 Z1579 32),Z5152,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2237,Z6098,Z2237,Z2237⟩,⟨Z3080,(R (R Z6907 u10 10) u74 74),Z3080,Z3080⟩⟩,⟨⟨Z989,Z4620,Z7597,Z989⟩,⟨(R (R Z1787 u3 3) u33 33),Z5311,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2350 48),Z6330,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3236 u55 55),(R (R (R Z7039 u10 10) u74 74) u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z289,Z3533,(R (R (R Z7239 u10 10) u74 74) u89 89),Z289⟩,⟨Z1255,Z4947,Z1255,Z1255⟩,⟨Z1973,Z5712,Z1973,Z1973⟩,⟨(R (R Z2652 u50 50) u51 51),Z6620,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z551,Z3721,(R Z7352 u89 89),Z551⟩,⟨Z1463,Z5050,Z1463,Z1463⟩,⟨Z2134,Z5926,Z2134,Z2134⟩,⟨Z2959,Z6787,Z2959,Z2959⟩⟩,⟨⟨Z724,Z3886,(R (R Z7513 u82 82) u89 89),Z724⟩,⟨(R u32 Z1628 32),Z5191,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6180 u10 10) u74 74) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,(R Z6935 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z1035,Z4738,(R Z7703 u89 89),Z1035⟩,⟨Z1834,Z5375,Z1834,Z1834⟩,⟨(R u112 Z2388 112),(R Z6375 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7071 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z329,Z3579,(R (R Z7258 u10 10) u74 74),Z329⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4972,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2007,Z5749,Z2007,Z2007⟩,⟨Z2748,Z6682,Z2748,Z2748⟩⟩,⟨⟨(R Z612 u74 74),Z3773,Z7381,(R Z612 u74 74)⟩,⟨(R u85 Z1507 85),Z5068,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2183,Z6002,Z2183,Z2183⟩,⟨Z2999,Z6813,Z2999,Z2999⟩⟩,⟨⟨Z764,Z4116,(R Z7531 u82 82),Z764⟩,⟨(R u96 Z1646 96),Z5236,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2308,(R (R Z6212 u10 10) u74 74),Z2308,Z2308⟩,⟨(R Z3152 u117 117),(R Z6956 u82 82),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1114,Z4795,Z7742,Z1114⟩,⟨Z1860,Z5453,Z1860,Z1860⟩,⟨(R u112 Z2429 112),Z6424,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3390,Z7152,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35927 ok35927)
