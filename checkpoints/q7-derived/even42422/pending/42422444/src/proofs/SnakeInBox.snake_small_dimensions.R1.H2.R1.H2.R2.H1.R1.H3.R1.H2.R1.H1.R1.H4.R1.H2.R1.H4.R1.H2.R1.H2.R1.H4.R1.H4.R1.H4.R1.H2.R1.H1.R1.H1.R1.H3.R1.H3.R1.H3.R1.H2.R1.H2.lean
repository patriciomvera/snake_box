import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s27273 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8855148809891132719132) (lf 115454224400434) (lf 1138821)) (node (lf 131403519221931) (lf 891801246301208588) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027432137) (lf 93461844148232) (lf 14027432137) (lf 14027432137)) (node (lf 139654890217690) (lf 8781397857995132813332) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 927837190414786698) (lf 8043681222930297585694) (lf 1107996566927245386) (lf 927837190414786698)) (node (lf 8120639543) (lf 945844442769276954) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 7305604284502109274124) (lf 14564368537) (lf 14564368537)) (node (lf 3490077) (lf 747682208323780634) (lf 3490077) (lf 3490077))) (node (node (lf 1253401) (lf 8043708253324154880046) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 17247830066) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 6124985643284297842702) (lf 14967038111) (lf 14967038111)) (node (lf 3424597) (lf 93465468026916) (lf 3424597) (lf 3424597))) (node (node (lf 1318945) (lf 9298239987019668127816) (lf 1318945) (lf 1318945)) (node (lf 14497218761) (lf 891789696731021320) (lf 14497218761) (lf 14497218761)) (node (lf 69826438094895) (lf 1107963581577969678) (lf 69826438094895) (lf 69826438094895)) (node (lf 6641584550441164013584) (lf 891803992664358950) (lf 6641584550441164013584) (lf 6641584550441164013584)))) (node (node (node (lf 4899151881) (lf 7379508363183486566428) (lf 1071972167417741362) (lf 4899151881)) (node (lf 8781505959783715651726) (lf 747686058359308302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119861130453138) (lf 7785037832) (lf 119861130453138) (lf 119861130453138)) (node (lf 140204578889967) (lf 1071938082557018132) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 7674638256168252850316) (lf 7379508369780556333096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 141301337702436) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510733373595) (lf 7305658327697637818380) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457325) (lf 84669375070234) (lf 3457325) (lf 3457325))) (node (node (lf 120407194837147) (lf 7822320306140008218676) (lf 120407194837147) (lf 120407194837147)) (node (lf 499761) (lf 10805379140) (lf 499761) (lf 499761)) (node (lf 1827025) (lf 693632412504244238) (lf 1827025) (lf 1827025)) (node (lf 3482023) (lf 6979878948) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 9372026971011221946454) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432139) (lf 78072305008648) (lf 14027432139) (lf 14027432139)) (node (lf 68727597867061) (lf 9224263827654508593166) (lf 68727597867061) (lf 68727597867061)) (node (lf 7822320286348798918672) (lf 1071947978564812838) (lf 7822320286348798918672) (lf 7822320286348798918672)))) (node (node (node (lf 24740957921293) (lf 8043699236229295472668) (lf 111058459639876) (lf 24740957921293)) (node (lf 11879686289) (lf 141296774578190) (lf 11879686289) (lf 11879686289)) (node (lf 118761551708308) (lf 945866977925742600) (lf 118761551708308) (lf 118761551708308)) (node (lf 3285391) (lf 909808495569223700) (lf 3285391) (lf 3285391))) (node (node (lf 1243039680132481045) (lf 9150485872852442087464) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 138001260044443) (lf 1157536166049300518) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369947) (lf 945832893065084940) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 8781541976481743814682) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 8043618185729653817398) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 1157560357452955718) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 1071934784022020110) (lf 66527500509225) (lf 66527500509225)) (node (lf 3187075) (lf 1126015363751493668) (lf 3187075) (lf 3187075))) (node (node (lf 12349415590) (lf 88520618311688) (lf 12349415590) (lf 12349415590)) (node (lf 131405666967755) (lf 747682203089190920) (lf 131405666967755) (lf 131405666967755)) (node (lf 140204444672183) (lf 1071934784425279502) (lf 140204444672183) (lf 140204444672183)) (node (lf 8043492068447412797464) (lf 93465468239914) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 7526974222789667537028) (lf 7379481342685233922078) (lf 9076707920249398837318) (lf 7526974222789667537028)) (node (lf 12617973941) (lf 1157540562887917588) (lf 12617973941) (lf 12617973941)) (node (lf 16577650899) (lf 6272532573176966791180) (lf 16577650899) (lf 16577650899)) (node (lf 3522833) (lf 891797393312612378) (lf 3522833) (lf 3522833))) (node (node (lf 7822230220957885309060) (lf 9372080988917983051816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107381) (lf 1157540564364312618) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 891789699818504204) (lf 16980353181) (lf 16980353181)) (node (lf 3162443) (lf 1107970178648277018) (lf 3162443) (lf 3162443))) (node (node (lf 8117288054694580748428) (lf 8043744288718243676218) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14362984647) (lf 141303216980072) (lf 14362984647) (lf 14362984647)) (node (lf 16980517037) (lf 765690006542303246) (lf 16980517037) (lf 16980517037)) (node (lf 7379382255796850196496) (lf 891803990382493734) (lf 7379382255796850196496) (lf 7379382255796850196496))) (node (node (lf 33538124898341) (lf 17247830024) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297806) (lf 115454224138248) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140754200232120) (lf 747678904554389524) (lf 140754200232120) (lf 140754200232120)) (node (lf 9298059816646293913624) (lf 9076707904856236048426) (lf 9298059816646293913624) (lf 9298059816646293913624))))) (node (node (node (node (lf 10000375941) (lf 6641584557038233780252) (lf 909835981346619442) (lf 10000375941)) (node (lf 105015105904807) (lf 1157555955514064908) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948497) (lf 945849385739436040) (lf 16174948497) (lf 16174948497)) (node (lf 139654822838458) (lf 765693305077186580) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 26939175854093) (lf 8855419026968287068190) (lf 9224444004624952574026) (lf 26939175854093)) (node (lf 8120639529) (lf 1107974029354909722) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 747674506507878412) (lf 1794139) (lf 1794139)) (node (lf 3473695) (lf 765696603612069914) (lf 3473695) (lf 3473695))) (node (node (lf 12416393365) (lf 9150539919346505515054) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 17247928370) (lf 12819325087) (lf 12819325087)) (node (lf 778333) (lf 7305577264003856629774) (lf 778333) (lf 778333)) (node (lf 3440993) (lf 4563812388) (lf 3440993) (lf 3440993))) (node (node (lf 270353) (lf 8043708269816829296716) (lf 270353) (lf 270353)) (node (lf 1486237360290627659) (lf 76973598670856) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140203773255855) (lf 945833992576860174) (lf 140203773255855) (lf 140203773255855)) (node (lf 7379472327789397770256) (lf 9224263840848648126502) (lf 7379472327789397770256) (lf 7379472327789397770256)))) (node (node (node (lf 40134926082057) (lf 6863008536317934354460) (lf 130849669234738) (lf 40134926082057)) (node (lf 3288719377) (lf 141296774037518) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158341) (lf 115454224400392) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445881521099197104318) (lf 909808493555908628) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10403094675) (lf 9150395800859894513704) (lf 10403094675) (lf 10403094675)) (node (lf 67624193450011) (lf 10805477412) (lf 67624193450011) (lf 67624193450011)) (node (lf 120410684874907) (lf 8781397853597086302220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195187) (lf 1125984577425653786) (lf 3195187) (lf 3195187))) (node (node (lf 120409073885339) (lf 7822347327737772490804) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 10805477444) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 693632414920163342) (lf 1810641) (lf 1810641)) (node (lf 3277173) (lf 945864778902454308) (lf 3277173) (lf 3277173))) (node (node (lf 1384489) (lf 9298276025712291807322) (lf 1384489) (lf 1384489)) (node (lf 13758980237) (lf 1125977980355592200) (lf 13758980237) (lf 13758980237)) (node (lf 1675407239156768820) (lf 909805197839646734) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 9150503874056812068880) (lf 93463052173354) (lf 9150503874056812068880) (lf 9150503874056812068880)))) (node (node (node (lf 1207006483456327693) (lf 8855392004271011168284) (lf 1071972167417741380) (lf 1207006483456327693)) (node (lf 16174686353) (lf 88520618442772) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587207) (lf 1107996566926999560) (lf 48934106587207) (lf 48934106587207)) (node (lf 3449251) (lf 945837292588253204) (lf 3449251) (lf 3449251))) (node (node (lf 99516339626131) (lf 8855364989270316662824) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150619963546) (lf 1157555957258895398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 1107962482066341900) (lf 6241820701) (lf 6241820701)) (node (lf 3473729) (lf 7748542322750639390746) (lf 3473729) (lf 3473729))) (node (node (lf 51129237069837) (lf 9372026953419035902006) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857270853) (lf 141300801011786) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361843598065704) (lf 6272640660667535507470) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391869) (lf 1126030756914511908) (lf 3391869) (lf 3391869))) (node (node (lf 3959791659) (lf 17247272968) (lf 3959791659) (lf 3959791659)) (node (lf 122609439695047) (lf 891797393312530440) (lf 122609439695047) (lf 122609439695047)) (node (lf 139654621749430) (lf 9224480000436622770190) (lf 139654621749430) (lf 139654621749430)) (node (lf 7822176175558769311768) (lf 1125993373518823466) (lf 7822176175558769311768) (lf 7822176175558769311768)))) (node (node (node (lf 7527046286980976582788) (lf 7822230222052832739358) (lf 945864781184254022) (lf 7527046286980976582788)) (node (lf 103366442524820) (lf 141297177231380) (lf 103366442524820) (lf 103366442524820)) (node (lf 9076798002144061571270) (lf 7748272099076415275020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326229) (lf 1071941381091786778) (lf 3326229) (lf 3326229))) (node (node (lf 12282224793) (lf 9150503889449974857772) (lf 12282224793) (lf 12282224793)) (node (lf 12685058221) (lf 141298653626410) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 9224281840953506480140) (lf 6376087583) (lf 6376087583)) (node (lf 3391821) (lf 91264028819492) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 9150566947541339553850) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 141303217029230) (lf 57729259987013) (lf 57729259987013)) (node (lf 1679533) (lf 765690008958222350) (lf 1679533) (lf 1679533)) (node (lf 6641530507245635469328) (lf 1071947978161668134) (lf 6641530507245635469328) (lf 6641530507245635469328))) (node (node (lf 11879686315) (lf 17247928328) (lf 11879686315) (lf 11879686315)) (node (lf 5436465229) (lf 137447141048328) (lf 5436465229) (lf 5436465229)) (node (lf 69827377979451) (lf 891794094777729044) (lf 69827377979451) (lf 69827377979451)) (node (lf 6198817663272125448220) (lf 945849388021465130) (lf 6198817663272125448220) (lf 6198817663272125448220))))) (node (node (node (node (lf 581641) (lf 6862963500321660567580) (lf 108859436351538) (lf 581641)) (node (lf 131404458746027) (lf 1125988426924900364) (lf 131404458746027) (lf 131404458746027)) (node (lf 185823505580115) (lf 1107978974740693000) (lf 185823505580115) (lf 185823505580115)) (node (lf 14020102025499227422780) (lf 8781415872393642328084) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 26939175837705) (lf 9372026940224896368670) (lf 115456506396754) (lf 26939175837705)) (node (lf 12416639129) (lf 141298653020196) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 891789696731217932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260709) (lf 8781415875692177211418) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 9150666020136072118318) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 141304022384690) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 8781316789903305113614) (lf 761945) (lf 761945)) (node (lf 3539297) (lf 6979731492) (lf 3539297) (lf 3539297))) (node (node (lf 1319057) (lf 9150666037728258162766) (lf 1319057) (lf 1319057)) (node (lf 113263389532298) (lf 78067741605896) (lf 113263389532298) (lf 113263389532298)) (node (lf 139654017433774) (lf 1107963581578117134) (lf 139654017433774) (lf 139654017433774)) (node (lf 7379481334988652527632) (lf 909818391979180070) (lf 7379481334988652527632) (lf 7379481334988652527632)))) (node (node (node (lf 13624254603) (lf 7822257242551085383708) (lf 945864778902454340) (lf 13624254603)) (node (lf 3288670225) (lf 1157533965415399438) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045637) (lf 137447141310472) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056893) (lf 1107966880113000468) (lf 1056893) (lf 1056893))) (node (node (lf 14161240211) (lf 8043618178033072422952) (lf 14161240211) (lf 14161240211)) (node (lf 67623924883483) (lf 765703198936973345) (lf 67623924883483) (lf 67623924883483)) (node (lf 8191345281055680184474) (lf 765688907030675468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326259) (lf 84669375217690) (lf 3326259) (lf 3326259))) (node (node (lf 120409073868947) (lf 8855392017465150701620) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105535) (lf 1157536168196784198) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 747675606019506190) (lf 2105561) (lf 2105561)) (node (lf 3252619) (lf 945866977925742628) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128485) (lf 9372081028500401651824) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 81368424022024) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827109511255) (lf 8781596013080202592270) (lf 69827109511255) (lf 69827109511255)) (node (lf 9372026932528314974224) (lf 93465468092458) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 86321394720901) (lf 9150566931048665137180) (lf 1108016358136594500) (lf 86321394720901)) (node (lf 168229171806259) (lf 88520618557460) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804250415315) (lf 115456506216456) (lf 135804250415315) (lf 135804250415315)) (node (lf 3358983) (lf 9224317874148572020756) (lf 3358983) (lf 3358983))) (node (node (lf 117110136316053) (lf 9298113868637915480104) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124077) (lf 1157562554328760358) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 76972793823244) (lf 14832853205) (lf 14832853205)) (node (lf 3178821) (lf 945840591928442906) (lf 3178821) (lf 3178821))) (node (node (lf 86322065875085) (lf 8855337977568157040698) (lf 86322065875085) (lf 86322065875085)) (node (lf 178126521466949) (lf 1157562556744679498) (lf 178126521466949) (lf 178126521466949)) (node (lf 1007691) (lf 7453232281387094294542) (lf 1007691) (lf 1007691)) (node (lf 3506557) (lf 7453250308979743342630) (lf 3506557) (lf 3506557))) (node (node (lf 96218878664843) (lf 10805084168) (lf 96218878664843) (lf 96218878664843)) (node (lf 122609439694991) (lf 84670180179976) (lf 122609439694991) (lf 122609439694991)) (node (lf 2039929) (lf 693635709831168020) (lf 2039929) (lf 2039929)) (node (lf 7822230218754297856024) (lf 8781541985277836836906) (lf 7822230218754297856024) (lf 7822230218754297856024)))) (node (node (node (lf 43432789811215) (lf 7600896314765679738910) (lf 9224444002425929318470) (lf 43432789811215)) (node (lf 11437512784544570728486) (lf 88521021095962) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973286937) (lf 666609713080860684) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 6272640667264605274138) (lf 3490073) (lf 3490073))) (node (node (lf 14429708435) (lf 7896026214343152943150) (lf 14429708435) (lf 14429708435)) (node (lf 16980091037) (lf 10805084210) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 9076743917160580661260) (lf 6375989279) (lf 6375989279)) (node (lf 3359055) (lf 1071947978161569828) (lf 3359055) (lf 3359055))) (node (node (lf 10551960966121102983182) (lf 9298239979323086733370) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 57730333745221) (lf 141304022384756) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523751535) (lf 9224137726864941989902) (lf 8523751535) (lf 8523751535)) (node (lf 8043483056850111528976) (lf 909818389160558630) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 11879686285) (lf 725157614727577612) (lf 11879686285) (lf 11879686285)) (node (lf 5436448785) (lf 891803990382395400) (lf 5436448785) (lf 5436448785)) (node (lf 8523833403) (lf 81371645378580) (lf 8523833403) (lf 8523833403)) (node (lf 6715326497336932417564) (lf 93466273841194) (lf 6715326497336932417564) (lf 6715326497336932417564))))) (node (node (node (node (lf 1179981587828293640) (lf 9297933718055750565916) (lf 111058459639858) (lf 1179981587828293640)) (node (lf 131403384938639) (lf 725164211931660302) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 111055640870920) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827243729007) (lf 891794094777843732) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 82209907429036952849055752) (lf 8855220874082240544808) (lf 9224480053213180903534) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 17247535140) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439179) (lf 76973598867468) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424553) (lf 84666959151130) (lf 3424553) (lf 3424553))) (node (node (lf 50031738740763) (lf 9371765743541136310324) (lf 50031738740763) (lf 50031738740763)) (node (lf 516157) (lf 141300800766020) (lf 516157) (lf 516157)) (node (lf 1056849) (lf 693632410356760590) (lf 1056849) (lf 1056849)) (node (lf 3342697) (lf 137447141163044) (lf 3342697) (lf 3342697))) (node (node (lf 160532187676709) (lf 9150566962934502342742) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535388921869) (lf 78069889089544) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194321) (lf 891790798524825614) (lf 16175194321) (lf 16175194321)) (node (lf 7822257235954015617040) (lf 945847188998209574) (lf 7822257235954015617040) (lf 7822257235954015617040)))) (node (node (node (lf 11476885643) (lf 9297996768450533867548) (lf 1126008766681628740) (lf 11476885643)) (node (lf 11879702697) (lf 88520216346638) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 1071965570347876360) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105597) (lf 8781541973183208931348) (lf 2105597) (lf 2105597))) (node (node (lf 46732801155093) (lf 9371783751342576058408) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393243) (lf 91270270042150) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 765688910251900940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359035) (lf 1125984577425801242) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539944263818) (lf 9150666023434607001652) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105533) (lf 1157555959406379078) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 891790796242845710) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408249) (lf 1107996566926999588) (lf 3408249) (lf 3408249))) (node (node (lf 89464347826477860678582280) (lf 88520081375240) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197523471) (lf 81370839941128) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684415537923154006) (lf 1071934784022577166) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 7822122132363240767512) (lf 1125993373518676010) (lf 7822122132363240767512) (lf 7822122132363240767512)))) (node (node (node (lf 95118293049477) (lf 6862945487022662680606) (lf 7748542346939895201862) (lf 95118293049477)) (node (lf 64324987412517) (lf 891801246838079508) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976631495) (lf 130849669234696) (lf 122609976631495) (lf 122609976631495)) (node (lf 3375377) (lf 747682203089272858) (lf 3375377) (lf 3375377))) (node (node (lf 7822122132367603810436) (lf 9298239969427482083368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389107765) (lf 141298653233194) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 7453376395475658784780) (lf 14832804045) (lf 14832804045)) (node (lf 3293509) (lf 84670180818970) (lf 3293509) (lf 3293509))) (node (node (lf 121506572230797) (lf 8043708259921224646714) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 115459526393938) (lf 118211393167559) (lf 118211393167559)) (node (lf 2072817) (lf 747675611254013966) (lf 2072817) (lf 2072817)) (node (lf 3473791) (lf 765703203903062054) (lf 3473791) (lf 3473791))) (node (node (lf 95669055742090) (lf 141300800765960) (lf 95669055742090) (lf 95669055742090)) (node (lf 131405532684431) (lf 3355738120) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445145505848) (lf 7748326146669990330388) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 7600959361861928157208) (lf 7748542331546732412970) (lf 7600959361861928157208) (lf 7600959361861928157208)))) (node (node (node (lf 113810124955787) (lf 9150422816960100646942) (lf 9076743951245441122378) (lf 113810124955787)) (node (lf 16577388711) (lf 88521021210650) (lf 16577388711) (lf 16577388711)) (node (lf 16711885015) (lf 666609717644263436) (lf 16711885015) (lf 16711885015)) (node (lf 3375389) (lf 7453232287984164061210) (lf 3375389) (lf 3375389))) (node (node (lf 117658348617874) (lf 8855337970971087274030) (lf 117658348617874) (lf 117658348617874)) (node (lf 4228341791) (lf 111061479538738) (lf 4228341791) (lf 4228341791)) (node (lf 17114587355) (lf 1107962482066784268) (lf 17114587355) (lf 17114587355)) (node (lf 3227987) (lf 93463052107812) (lf 3227987) (lf 3227987))) (node (node (lf 10671579279) (lf 8855365006862502707272) (lf 10671579279) (lf 10671579279)) (node (lf 118761216090310) (lf 747674506507681800) (lf 118761216090310) (lf 118761216090310)) (node (lf 69826572574767) (lf 945833992576712718) (lf 69826572574767) (lf 69826572574767)) (node (lf 7379409277394614468624) (lf 91267250290726) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 61026049810471) (lf 747686058225090572) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448525) (lf 1071947978161569800) (lf 14027448525) (lf 14027448525)) (node (lf 140204713140443) (lf 7305658332095684329492) (lf 140204713140443) (lf 140204713140443)) (node (lf 7600770212876601507868) (lf 9224443987032766529578) (lf 7600770212876601507868) (lf 7600770212876601507868)))))) (node (node (node (node (node (lf 1204357) (lf 9150296715071022415900) (lf 6979878962) (lf 1204357)) (node (lf 97318524477583) (lf 909815644810723340) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 93463052107784) (lf 14027432081) (lf 14027432081)) (node (lf 139654890217658) (lf 747678909788897300) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 927837191354318991) (lf 8043699237328807100446) (lf 1126010965705162826) (lf 927837191354318991)) (node (lf 3825639449) (lf 88521021653018) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 7748326142271943819276) (lf 16711885001) (lf 16711885001)) (node (lf 3359007) (lf 9076545766473557393434) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028833030774804) (lf 8855364992568851546158) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 96114251522628260181950494) (lf 130852689133618) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587343) (lf 6272559595874242691086) (lf 17114587343) (lf 17114587343)) (node (lf 3359067) (lf 1071950177184858148) (lf 3359067) (lf 3359067))) (node (node (lf 270367) (lf 9372026963314640552008) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 909804095508938760) (lf 1663051) (lf 1663051)) (node (lf 140203907735759) (lf 1125977980355887118) (lf 140203907735759) (lf 140203907735759)) (node (lf 7379454313390888255504) (lf 8781541983078813581350) (lf 7379454313390888255504) (lf 7379454313390888255504)))) (node (node (node (lf 22541666230281) (lf 7822230220953321111580) (lf 115456506216498) (lf 22541666230281)) (node (lf 8781505959783715618958) (lf 1157516373229092878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 137447141163016) (lf 1744981) (lf 1744981)) (node (lf 140204578824415) (lf 81371645493268) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 936845490254913678) (lf 7527082322370501181480) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 34638576115755) (lf 10805379108) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003676356819) (lf 7453232280287582666764) (lf 138003676356819) (lf 138003676356819)) (node (lf 3506477) (lf 1071941381091901466) (lf 3506477) (lf 3506477))) (node (node (lf 102814874558611) (lf 7822338320538517733428) (lf 102814874558611) (lf 102814874558611)) (node (lf 499745) (lf 17247830084) (lf 499745) (lf 499745)) (node (lf 2105567) (lf 7305604285601620901902) (lf 2105567) (lf 2105567)) (node (lf 3506545) (lf 130849266237476) (lf 3506545) (lf 3506545))) (node (node (lf 11678318759) (lf 9372062999808240975958) (lf 11678318759) (lf 11678318759)) (node (lf 114912724082829) (lf 1071934784021839880) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528305913909) (lf 7748542316153569624078) (lf 66528305913909) (lf 66528305913909)) (node (lf 8043681215233716191248) (lf 9076870032243798425638) (lf 8043681215233716191248) (lf 8043681215233716191248)))) (node (node (node (lf 42333143965709) (lf 9150503880653881835548) (lf 1107996566926999620) (lf 42333143965709)) (node (lf 16174686381) (lf 1157560353694859278) (lf 16174686381) (lf 16174686381)) (node (lf 120960574963860) (lf 111057654333448) (lf 120960574963860) (lf 120960574963860)) (node (lf 3318163) (lf 909808496374530068) (lf 3318163) (lf 3318163))) (node (node (lf 1243039680132513813) (lf 9298059825442386935848) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 855787295844155546) (lf 945847192018108454) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869853) (lf 76972793675788) (lf 6241869853) (lf 6241869853)) (node (lf 3375425) (lf 891797396399898650) (lf 3375425) (lf 3375425))) (node (node (lf 33537051025429) (lf 9371846809433940754486) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105521) (lf 1157562556476244038) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098120) (lf 78073110495246) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3219847) (lf 130849266532388) (lf 3219847) (lf 3219847))) (node (node (lf 12349472937) (lf 141297176444936) (lf 12349472937) (lf 12349472937)) (node (lf 114912858300559) (lf 765696601867108360) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775308983) (lf 9224443971639603740686) (lf 136905775308983) (lf 136905775308983)) (node (lf 6420223625954293252120) (lf 1071950177185071146) (lf 6420223625954293252120) (lf 6420223625954293252120)))) (node (node (node (lf 7527046280383705464964) (lf 8043564129339985739806) (lf 9224281872839343685702) (lf 7527046280383705464964)) (node (lf 103366442524820) (lf 88520618999828) (lf 103366442524820) (lf 103366442524820)) (node (lf 135804653068487) (lf 639588116256112652) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178773) (lf 909811792090529818) (lf 3178773) (lf 3178773))) (node (node (lf 10671562899) (lf 7822230229749414133804) (lf 10671562899) (lf 10671562899)) (node (lf 12685107373) (lf 141298653528106) (lf 12685107373) (lf 12685107373)) (node (lf 6376087639) (lf 9076689873965052117004) (lf 6376087639) (lf 6376087639)) (node (lf 3244363) (lf 1125984577426194458) (lf 3244363) (lf 3244363))) (node (node (lf 8117414157133615939732) (lf 9298122885732774887482) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646665) (lf 10805477480) (lf 1646665) (lf 1646665)) (node (lf 16174915757) (lf 7305676343195658960910) (lf 16174915757) (lf 16174915757)) (node (lf 7822104113566684741648) (lf 909818389160411174) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 24741897609229) (lf 130852689133576) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 6979616776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 765693303332306964) (lf 2056315) (lf 2056315)) (node (lf 9371846792941266337816) (lf 9224281857446180896810) (lf 9371846792941266337816) (lf 9371846792941266337816))))) (node (node (node (node (lf 9933258885) (lf 6862945485923151052828) (lf 945864778902454322) (lf 9933258885)) (node (lf 96218744414351) (lf 88520082227212) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 93465468026888) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 7453250299084138692628) (lf 2072701) (lf 2072701))) (node (node (lf 44531361898509) (lf 9150566932148176764958) (lf 1126010965705261130) (lf 44531361898509)) (node (lf 8120639513) (lf 1157560354500165658) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278171) (lf 765688905285795852) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490079) (lf 7305676349792728727578) (lf 3490079) (lf 3490079))) (node (node (lf 14563877013) (lf 9298113871936450363438) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 135250735710258) (lf 17114325179) (lf 17114325179)) (node (lf 778329) (lf 7453151216593801478158) (lf 778329) (lf 778329)) (node (lf 3473761) (lf 108856349179940) (lf 3473761) (lf 3473761))) (node (node (lf 1319071) (lf 8855401038958056620110) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 1107962482066030600) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654084813006) (lf 78072305451022) (lf 139654084813006) (lf 139654084813006)) (node (lf 7527046280379342618640) (lf 7748542329347709157414) (lf 7527046280379342618640) (lf 7527046280379342618640)))) (node (node (node (lf 9597722763) (lf 8043600157037493141532) (lf 1126030756914511922) (lf 9597722763)) (node (lf 3288703017) (lf 88520216051726) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 6979878920) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445881518900173848766) (lf 81370840334356) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14161191059) (lf 9150404808059149271080) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 17247928356) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855771) (lf 747674511742386188) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227955) (lf 891797393312874522) (lf 3227955) (lf 3227955))) (node (node (lf 102815008776331) (lf 8855364995867386429492) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564857) (lf 17247928388) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 8781343811501069385742) (lf 2105565) (lf 2105565)) (node (lf 3309941) (lf 1071965570347876388) (lf 3309941) (lf 3309941))) (node (node (lf 22542605918217) (lf 9372063002007264231514) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432077) (lf 81366276538376) (lf 14027432077) (lf 14027432077)) (node (lf 1675405039931916340) (lf 9076707889463073259534) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 8043708236831480463376) (lf 891806189405749290) (lf 8043708236831480463376) (lf 8043708236831480463376)))) (node (node (node (lf 1207006484530167821) (lf 9298113862040845713436) (lf 130849266532420) (lf 1207006484530167821)) (node (lf 1378133375436881971) (lf 747686058761961492) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 52232641470535) (lf 1126010965704917000) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 8781596016378737475604) (lf 3482023) (lf 3482023))) (node (node (lf 86321931657349) (lf 9150512894450206359592) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126003273486385306) (lf 91270270582822) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369933) (lf 891789696731480076) (lf 8389369933) (lf 8389369933)) (node (lf 3506497) (lf 909811794909413402) (lf 3506497) (lf 3506497))) (node (node (lf 85837127537679366701088780) (lf 9372062982216054931510) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459212463857270853) (lf 1157555959674814538) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1007727) (lf 747675606824828942) (lf 1007727) (lf 1007727)) (node (lf 3416479) (lf 765703199473877030) (lf 3416479) (lf 3416479))) (node (node (lf 3959808043) (lf 141298384551944) (lf 3959808043) (lf 3959808043)) (node (lf 131405532717255) (lf 909811792090447880) (lf 131405532717255) (lf 131405532717255)) (node (lf 136356019486902) (lf 693635708891643924) (lf 136356019486902) (lf 136356019486902)) (node (lf 7527046284777389129752) (lf 7453376411968333201450) (lf 7527046284777389129752) (lf 7527046284777389129752)))) (node (node (node (lf 1171471) (lf 6863008537417445982238) (lf 1071965570348154950) (lf 1171471)) (node (lf 1499191) (lf 1157560354097512468) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 639588119879991308) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 84670180261914) (lf 3408153) (lf 3408153))) (node (node (lf 14429708441) (lf 9372026947921477763116) (lf 14429708441) (lf 14429708441)) (node (lf 12685058205) (lf 1157560355573907498) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 945832894541742092) (lf 8523604055) (lf 8523604055)) (node (lf 3457357) (lf 891803990382395428) (lf 3457357) (lf 3457357))) (node (node (lf 34636696870927) (lf 9298140900131284402234) (lf 34636696870927) (lf 34636696870927)) (node (lf 40136939708425) (lf 1157560360137310318) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980222125) (lf 8781415869095107444750) (lf 16980222125) (lf 16980222125)) (node (lf 6862891436130552741904) (lf 91267250143270) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 103915460059277) (lf 135250735710216) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 765703198936973320) (lf 5436465169) (lf 5436465169)) (node (lf 8389615707) (lf 909808493555646484) (lf 8389615707) (lf 8389615707)) (node (lf 6346391615862070296604) (lf 9076743933653255077930) (lf 6346391615862070296604) (lf 6346391615862070296604))))) (node (node (node (node (lf 319503) (lf 7379472334386467536924) (lf 945866977925742642) (lf 319503)) (node (lf 131403384971407) (lf 1157562552583929868) (lf 131403384971407) (lf 131403384971407)) (node (lf 185823505596499) (lf 1125993373518610440) (lf 185823505596499) (lf 185823505596499)) (node (lf 14020102025498824769596) (lf 765693308298412052) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 82208726765350394861289480) (lf 7527046293573482151976) (lf 1071972167820623954) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 10804936740) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 945832893064970252) (lf 67626072694811) (lf 67626072694811)) (node (lf 3309861) (lf 765696606833295386) (lf 3309861) (lf 3309861))) (node (node (lf 32437673631771) (lf 9372026949020989390894) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 108862456250436) (lf 12819226783) (lf 12819226783)) (node (lf 761937) (lf 666610817961197582) (lf 761937) (lf 761937)) (node (lf 3211625) (lf 130849266090020) (lf 3211625) (lf 3211625))) (node (node (lf 29140078370853) (lf 9372062995410194464846) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860459298954) (lf 747675606019325960) (lf 119860459298954) (lf 119860459298954)) (node (lf 1974385) (lf 1125977980356034574) (lf 1974385) (lf 1974385)) (node (lf 8043564121643404345360) (lf 9076707902657212792870) (lf 8043564121643404345360) (lf 8043564121643404345360)))) (node (node (node (lf 10403045515) (lf 8043618171436002656284) (lf 108858631045188) (lf 10403045515)) (node (lf 7583703081) (lf 1157536164438687758) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 909835981346619400) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056889) (lf 7453376399873705295892) (lf 1056889) (lf 1056889))) (node (node (lf 1220629) (lf 8855274917277769089064) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 765703206922960934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 7305676342096147333132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359031) (lf 1071941381092048922) (lf 3359031) (lf 3359031))) (node (node (lf 6862900449933387776138) (lf 9150539922645040398388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548473) (lf 945864784204152902) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 765690004797423630) (lf 1777825) (lf 1777825)) (node (lf 3277175) (lf 111057654333476) (lf 3277175) (lf 3277175))) (node (node (lf 57728185999397) (lf 9372081032898448162936) (lf 57728185999397) (lf 57728185999397)) (node (lf 43435743043599) (lf 891794094777597960) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511223) (lf 945833994858676238) (lf 69827109511223) (lf 69827109511223)) (node (lf 5829873772398985314328) (lf 1071950177184923690) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 95117487743109) (lf 9298140883638609985564) (lf 1126030756914511940) (lf 95117487743109)) (node (lf 1482805) (lf 141297176690708) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 1126015363751493640) (lf 14564384979) (lf 14564384979)) (node (lf 3383707) (lf 81371645935636) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 9298140890235679752232) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 93469293297706) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 1071933684510654476) (lf 14832853197) (lf 14832853197)) (node (lf 3195205) (lf 9076743924857162055706) (lf 3195205) (lf 3195205))) (node (node (lf 103914386186389) (lf 9298059835337991585850) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 141301337882706) (lf 1630279) (lf 1630279)) (node (lf 1007659) (lf 7748380186566983991310) (lf 1007659) (lf 1007659)) (node (lf 3539325) (lf 7748398214159633039398) (lf 3539325) (lf 3539325))) (node (node (lf 102816082649227) (lf 17247535112) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 1107970178647539720) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528440393833) (lf 693635711039127572) (lf 66528440393833) (lf 66528440393833)) (node (lf 7379517368183718068248) (lf 891806192492920874) (lf 7379517368183718068248) (lf 7379517368183718068248)))) (node (node (node (lf 43433863553039) (lf 7822257243650597011486) (lf 945866979402203210) (lf 43433863553039)) (node (lf 12416639143) (lf 747686059164614682) (lf 12416639143) (lf 12416639143)) (node (lf 8120901657) (lf 666609714020384780) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 747682203894595610) (lf 3522841) (lf 3522841))) (node (node (lf 14429905043) (lf 9150404811357684154414) (lf 14429905043) (lf 14429905043)) (node (lf 9298010295745849426076) (lf 17247535154) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8523603999) (lf 9224317869750525509644) (lf 8523603999) (lf 8523603999)) (node (lf 3457359) (lf 91267250044964) (lf 3457359) (lf 3457359))) (node (node (lf 10551960982613844549658) (lf 9372026955618059157562) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 57729259970569) (lf 1157562559697469558) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 78069889384462) (lf 7584211023) (lf 7584211023)) (node (lf 9371648630159615164432) (lf 945847186716393510) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 12684992653) (lf 1157503178955145228) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 909818389160312840) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 6272640663966070390804) (lf 69827243499579) (lf 69827243499579)) (node (lf 6862900449926877265948) (lf 1125993373519118378) (lf 6862900449926877265948) (lf 6862900449926877265948))))) (node (node (node (node (lf 1677860873) (lf 9371720694350722990108) (lf 1107996566926999602) (lf 1677860873)) (node (lf 7010555477762724118670) (lf 1157509776159227918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 981902380739747986) (lf 115454224252936) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69826975227967) (lf 909808493555761172) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 97316511015053) (lf 9150368779262130241576) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 108862456250404) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 6272640659568023879692) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457321) (lf 891797393312727066) (lf 3457321) (lf 3457321))) (node (node (lf 1270046982769180699) (lf 7527109350565335220276) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 516153) (lf 115454224400417) (lf 516153) (lf 516153)) (node (lf 106390194915959185433296928) (lf 6125012664882062114830) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506539) (lf 108856349327396) (lf 3506539) (lf 3506539))) (node (node (lf 1368103) (lf 9298140915524447191126) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 891790796242665480) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194289) (lf 8781541969884674048014) (lf 16175194289) (lf 16175194289)) (node (lf 8043618164838932889616) (lf 9224317884044176670758) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 13624369291) (lf 9371783744745506291740) (lf 945866977925742660) (lf 13624369291)) (node (lf 11879702673) (lf 141296774479886) (lf 11879702673) (lf 11879702673)) (node (lf 120960776315090) (lf 108859436351496) (lf 120960776315090) (lf 120960776315090)) (node (lf 2105593) (lf 891794097865015316) (lf 2105593) (lf 2105593))) (node (node (lf 46732801187861) (lf 7600959370658021179432) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 141298384650278) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 9076563773175485513740) (lf 1810525) (lf 1810525)) (node (lf 3506491) (lf 7453376403172240179226) (lf 3506491) (lf 3506491))) (node (node (lf 8043618171440365453450) (lf 9372026952319524274228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515697) (lf 108862456627270) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 909805195020763150) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424633) (lf 1126010965704917028) (lf 3424633) (lf 3424633))) (node (node (lf 101166882300070) (lf 141296639508488) (lf 101166882300070) (lf 101166882300070)) (node (lf 100948774286038799349235726) (lf 1071938082556772360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1684412239320891446) (lf 78073111052302) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 8043483061248158040088) (lf 891806189405896746) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 112710479093893) (lf 8043537107742221467678) (lf 909835983359918150) (lf 112710479093893)) (node (lf 64324987412501) (lf 1157536164841340948) (lf 64324987412501) (lf 64324987412501)) (node (lf 14967038163) (lf 1126030756914511880) (lf 14967038163) (lf 14967038163)) (node (lf 3440913) (lf 765696601867190298) (lf 3440913) (lf 3440913))) (node (node (lf 7822230220957885309074) (lf 9372026945722454507560) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094009373) (lf 891806195512819754) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 7748524300655548481548) (lf 16980353237) (lf 16980353237)) (node (lf 3342661) (lf 1107970178648178714) (lf 3342661) (lf 3342661))) (node (node (lf 121506572181645) (lf 8043735281518988918842) (lf 121506572181645) (lf 121506572181645)) (node (lf 117661570236615) (lf 141301337981010) (lf 117661570236615) (lf 117661570236615)) (node (lf 1974477) (lf 9076545759876487626766) (lf 1974477) (lf 1974477)) (node (lf 3506559) (lf 9076563787469136674854) (lf 3506559) (lf 3506559))) (node (node (lf 102266125508746) (lf 115459526115336) (lf 102266125508746) (lf 102266125508746)) (node (lf 8781650092566125297862) (lf 4563697672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955257345633878072) (lf 693635713455046676) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 7822320290746845429784) (lf 909820590197129258) (lf 7822320290746845429784) (lf 7822320290746845429784)))) (node (node (node (lf 113811198828687) (lf 9297996769550045495326) (lf 9224317903835385970762) (lf 113811198828687)) (node (lf 1107989974287311014) (lf 88521021358106) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384921) (lf 8781316788803793485836) (lf 14564384921) (lf 14564384921)) (node (lf 3391773) (lf 7748380193164053757978) (lf 3391773) (lf 3391773))) (node (node (lf 117659959230610) (lf 9150485876150976970798) (lf 117659959230610) (lf 117659959230610)) (node (lf 8523341883) (lf 141300800766002) (lf 8523341883) (lf 8523341883)) (node (lf 14967070879) (lf 1125976880844701708) (lf 14967070879) (lf 14967070879)) (node (lf 3277139) (lf 891806189405683748) (lf 3277139) (lf 3277139))) (node (node (lf 122606218076303) (lf 9150512912042392404040) (lf 122606218076303) (lf 122606218076303)) (node (lf 13960290502) (lf 765688905285599240) (lf 13960290502) (lf 13960290502)) (node (lf 62129856700463) (lf 78072305303566) (lf 62129856700463) (lf 62129856700463)) (node (lf 7822131135164449013776) (lf 1125991174495567910) (lf 7822131135164449013776) (lf 7822131135164449013776))) (node (node (lf 61026049777679) (lf 747674512614801420) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 91267250044936) (lf 14027448521) (lf 14027448521)) (node (lf 140204713140411) (lf 7453232284685629177876) (lf 140204713140411) (lf 140204713140411)) (node (lf 7822131141761518780444) (lf 1107978974741299242) (lf 7822131141761518780444) (lf 7822131141761518780444)))))) (node (node (node (node (node (lf 1204363) (lf 9297870667660967264284) (lf 130849266237490) (lf 1204363)) (node (lf 131403519221927) (lf 945844441829752844) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948553) (lf 891806189405683720) (lf 16174948553) (lf 16174948553)) (node (lf 1144052860663316666) (lf 9224119715764967358484) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 927837191354310794) (lf 8043708244528061857822) (lf 1071967769774112842) (lf 927837191354310794)) (node (lf 8120639541) (lf 1071945232335880218) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 693631315408535564) (lf 14564270233) (lf 14564270233)) (node (lf 3408159) (lf 9224119719063502241818) (lf 3408159) (lf 3408159))) (node (node (lf 10330573028833030774792) (lf 9150512897748741242926) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 141303216980018) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 666610813532012558) (lf 14966972575) (lf 14966972575)) (node (lf 3318163) (lf 93466273333284) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 9298276015816687157320) (lf 270365) (lf 270365)) (node (lf 5302231115) (lf 945832893064773640) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735727) (lf 891790796243107854) (lf 140203907735727) (lf 140203907735727)) (node (lf 7527028265980833103888) (lf 891803993469665318) (lf 7527028265980833103888) (lf 7527028265980833103888)))) (node (node (node (lf 40133852274697) (lf 7896017197248293535772) (lf 1108000964973576242) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 1157518572252381198) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 108856349327368) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204578824383) (lf 1107966880112853012) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 936845490254913676) (lf 7822230227550390878248) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 34638576115739) (lf 17247830052) (lf 34638576115739) (lf 34638576115739)) (node (lf 138003676356811) (lf 7748380185467472363532) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522861) (lf 84670180376602) (lf 3522861) (lf 3522861))) (node (node (lf 120407060603027) (lf 8855355988668131672116) (lf 120407060603027) (lf 120407060603027)) (node (lf 466993) (lf 141303216980036) (lf 466993) (lf 466993)) (node (lf 1826977) (lf 7453178238191565750286) (lf 1826977) (lf 1826977)) (node (lf 3539313) (lf 7785185316) (lf 3539313) (lf 3539313))) (node (node (lf 12215189671) (lf 9298239996915272777818) (lf 12215189671) (lf 12215189671)) (node (lf 14832738507) (lf 78073110315016) (lf 14832738507) (lf 14832738507)) (node (lf 68727329169461) (lf 909805197034340366) (lf 68727329169461) (lf 68727329169461)) (node (lf 9371846788543219826704) (lf 9224443984833743274022) (lf 9371846788543219826704) (lf 9371846788543219826704)))) (node (node (node (lf 42334217707533) (lf 8043708243428550230044) (lf 1126010965704917060) (lf 42334217707533)) (node (lf 11879653521) (lf 1157562552718147598) (lf 11879653521) (lf 11879653521)) (node (lf 120960776315028) (lf 1071967769371164680) (lf 120960776315028) (lf 120960776315028)) (node (lf 3350935) (lf 9076707892761608142868) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657363) (lf 9371846801737359360040) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126004373065261226) (lf 1157540564095877158) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241820749) (lf 1071933684510507020) (lf 6241820749) (lf 6241820749)) (node (lf 3408193) (lf 9076689881661633511450) (lf 3408193) (lf 3408193))) (node (node (lf 51129237069845) (lf 7896134305132256542774) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105505) (lf 945866983227408458) (lf 2105505) (lf 2105505)) (node (lf 1621361844068098088) (lf 1107963581577854990) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3244411) (lf 7785480228) (lf 3244411) (lf 3244411))) (node (node (lf 1400875) (lf 88521021014024) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 84665750994952) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204310192311) (lf 1107963581578510350) (lf 140204310192311) (lf 140204310192311)) (node (lf 6641584554839210524696) (lf 93466273546282) (lf 6641584554839210524696) (lf 6641584554839210524696)))) (node (node (node (lf 7527046286980976582794) (lf 7379508364282998194206) (lf 945864780378947654) (lf 7527046286980976582794)) (node (lf 12349513876) (lf 81371645354004) (lf 12349513876) (lf 12349513876)) (node (lf 14967038151) (lf 639588117464072204) (lf 14967038151) (lf 14967038151)) (node (lf 3277077) (lf 945840589646364698) (lf 3277077) (lf 3277077))) (node (node (lf 12282175635) (lf 8043618180232095678508) (lf 12282175635) (lf 12282175635)) (node (lf 12685107357) (lf 1157555957527330858) (lf 12685107357) (lf 12685107357)) (node (lf 6376087631) (lf 7748542315054057996300) (lf 6376087631) (lf 6376087631)) (node (lf 3293515) (lf 765703198936973348) (lf 3293515) (lf 3293515))) (node (node (lf 8117414157133615939724) (lf 9371909862027747311674) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453701) (lf 17247928424) (lf 44535120453701) (lf 44535120453701)) (node (lf 2072781) (lf 7453250295785603809294) (lf 2072781) (lf 2072781)) (node (lf 8043465042451602014224) (lf 945847186716246054) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 11068316686594672508940) (lf 141303216979976) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8781650092016033906830) (lf 130849265975304) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523849851) (lf 81367216193556) (lf 8523849851) (lf 8523849851)) (node (lf 7822338305145354944536) (lf 945849387216158762) (lf 7822338305145354944536) (lf 7822338305145354944536))))) (node (node (node (node (lf 122889) (lf 7379454319987958022172) (lf 108858631045170) (lf 122889)) (node (lf 131403384971431) (lf 141296640360460) (lf 131403384971431) (lf 131403384971431)) (node (lf 1522266157846528083) (lf 1071950177184858120) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727732084829) (lf 7748398204264028389396) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 26939175854089) (lf 9298140884738121613342) (lf 9224480033421971603530) (lf 26939175854089)) (node (lf 12416639157) (lf 1125988427864424474) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 76969169682444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 7748398207562563272730) (lf 3178789) (lf 3178789))) (node (node (lf 14564139161) (lf 9150548926545760272430) (lf 14564139161) (lf 14564139161)) (node (lf 12819292335) (lf 141303753916466) (lf 12819292335) (lf 12819292335)) (node (lf 778321) (lf 7748299121773691174926) (lf 778321) (lf 778321)) (node (lf 3490145) (lf 111055640870948) (lf 3490145) (lf 3490145))) (node (node (lf 1319069) (lf 9150548944137946316878) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 666610811518697480) (lf 120410282221707) (lf 120410282221707)) (node (lf 139654084812974) (lf 1071934784022282254) (lf 139654084812974) (lf 139654084812974)) (node (lf 7822194185559232315408) (lf 909818391173873702) (lf 7822194185559232315408) (lf 7822194185559232315408)))) (node (node (node (lf 10403029131) (lf 7527109337371195686940) (lf 135247850012722) (lf 10403029131)) (node (lf 3288702993) (lf 141296774184974) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158293) (lf 130849266237448) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105473) (lf 1071938082557165588) (lf 2105473) (lf 2105473))) (node (node (lf 1269907) (lf 9371765736944066543656) (lf 1269907) (lf 1269907)) (node (lf 67623924949035) (lf 141303753916452) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407790235) (lf 9224119711366920847372) (lf 138003407790235) (lf 138003407790235)) (node (lf 3277107) (lf 909811792090791962) (lf 3277107) (lf 3277107))) (node (node (lf 120407194820747) (lf 9150512901047276126260) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564849) (lf 141303753916484) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 693632415725469710) (lf 1810593) (lf 1810593)) (node (lf 3342709) (lf 108859436351524) (lf 3342709) (lf 3342709))) (node (node (lf 57727112241189) (lf 9298276037806919712880) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280989769868) (lf 765693303332175880) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1675407238955171892) (lf 9224281842053018107918) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 8855391997673941401616) (lf 909820588183666730) (lf 8855391997673941401616) (lf 8855391997673941401616)))) (node (node (node (lf 95118293049483) (lf 9371900838335818137628) (lf 7785480260) (lf 95118293049483)) (node (lf 168228903354419) (lf 1157516373631746068) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426781003847) (lf 115455700910088) (lf 65426781003847) (lf 65426781003847)) (node (lf 3514795) (lf 945837293393559572) (lf 3514795) (lf 3514795))) (node (node (lf 99516071190661) (lf 9371873823335123632168) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998013082) (lf 141298385190950) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241755165) (lf 909804095509397516) (lf 6241755165) (lf 6241755165)) (node (lf 3522881) (lf 945840591123136538) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736280076) (lf 9372080996614564446262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178125984563269) (lf 141300801110090) (lf 178125984563269) (lf 178125984563269)) (node (lf 909387) (lf 747675608032788494) (lf 909387) (lf 909387)) (node (lf 3441021) (lf 765703200681836582) (lf 3441021) (lf 3441021))) (node (node (lf 1342104577880981547) (lf 141298653020168) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 113813078204559) (lf 945840589646282760) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144050661371592886) (lf 6125012668180596998164) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 7379481339386699038744) (lf 7748524317148222898218) (lf 7379481339386699038744) (lf 7379481339386699038744)))) (node (node (node (lf 2080514063) (lf 8043600158137004769310) (lf 108859436630086) (lf 2080514063)) (node (lf 65425170161715) (lf 1125988427461771284) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901719) (lf 639588120685297676) (lf 8120901719) (lf 8120901719)) (node (lf 3424537) (lf 1107970178647621658) (lf 3424537) (lf 3424537))) (node (node (lf 14429905049) (lf 7379508373079091216430) (lf 14429905049) (lf 14429905049)) (node (lf 12684992669) (lf 1125993376136511530) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 8781596011980690964492) (lf 6376054815) (lf 6376054815)) (node (lf 3490125) (lf 909818389160312868) (lf 3490125) (lf 3490125))) (node (node (lf 52228882915343) (lf 9371927876426256826426) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 1157562559160598638) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554572898476) (lf 765690009763528718) (lf 138554572898476) (lf 138554572898476)) (node (lf 7379400270195359711248) (lf 1125991174495420454) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 12684992683) (lf 137449758998536) (lf 12684992683) (lf 12684992683)) (node (lf 5436448841) (lf 91262820859912) (lf 5436448841) (lf 5436448841)) (node (lf 8389615675) (lf 945837291111481364) (lf 8389615675) (lf 8389615675)) (node (lf 6420178592157042720796) (lf 9224317886243199926314) (lf 6420178592157042720796) (lf 6420178592157042720796))))) (node (node (node (node (lf 581647) (lf 7822194192156302082076) (lf 111057654333490) (lf 581647)) (node (lf 105015105872015) (lf 725160913396727822) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 4563812360) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153060609606779068) (lf 9224137730163476873236) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 82209907429036952849072140) (lf 7379481348182792060968) (lf 9224444009022999085138) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 17247387684) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 76972793561100) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326245) (lf 9076563780872066908186) (lf 3326245) (lf 3326245))) (node (node (lf 50029859676187) (lf 9372062977818008420398) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 141300532297796) (lf 17114325167) (lf 17114325167)) (node (lf 729169) (lf 9076464695083194810382) (lf 729169) (lf 729169)) (node (lf 3260777) (lf 7785037860) (lf 3260777) (lf 3260777))) (node (node (lf 160531650773029) (lf 9372026969911710318676) (lf 160531650773029) (lf 160531650773029)) (node (lf 119860593516682) (lf 765690004797243400) (lf 119860593516682) (lf 119860593516682)) (node (lf 13577380161132323012656) (lf 7453376396575170412558) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 7822230214356251344912) (lf 9224281855247157641254) (lf 7822230214356251344912) (lf 7822230214356251344912)))) (node (node (node (lf 11476787339) (lf 8855274910680699322396) (lf 1071965570347876420) (lf 11476787339)) (node (lf 7583703057) (lf 945844441963970574) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 945864778902454280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1056881) (lf 7748524305053594992660) (lf 1056881) (lf 1056881))) (node (node (lf 29139004497941) (lf 9150422822457658785832) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 765703204775477286) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 7748398199865981878284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506487) (lf 84670180524058) (lf 3506487) (lf 3506487))) (node (node (lf 8043492070650799079562) (lf 9298113875234985246772) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548465) (lf 108862456528966) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 78068681310222) (lf 2105553) (lf 2105553)) (node (lf 3309943) (lf 1071967769371164708) (lf 3309943) (lf 3309943))) (node (node (lf 57727112224777) (lf 10805583880) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 909808493555515400) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440148023) (lf 9076743918260092289038) (lf 66528440148023) (lf 66528440148023)) (node (lf 6862891440528599253016) (lf 93466273398826) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 112709673787525) (lf 9371927859933582409756) (lf 137447141703748) (lf 112709673787525)) (node (lf 31339638579221) (lf 81368424128532) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384967) (lf 130849266532360) (lf 14564384967) (lf 14564384967)) (node (lf 3244301) (lf 1071938082960162836) (lf 3244301) (lf 3244301))) (node (node (lf 117110136348821) (lf 9371927866530652176424) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107771) (lf 141298653085738) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 76973599129612) (lf 16980353243) (lf 16980353243)) (node (lf 3227973) (lf 9224317877447106904090) (lf 3227973) (lf 3227973))) (node (node (lf 121506572230805) (lf 9371846811632964010042) (lf 121506572230805) (lf 121506572230805)) (node (lf 5839069255) (lf 1157555960211685458) (lf 5839069255) (lf 5839069255)) (node (lf 614443) (lf 747675610448707598) (lf 614443) (lf 614443)) (node (lf 3359103) (lf 765703203097755686) (lf 3359103) (lf 3359103))) (node (node (lf 837765199746654346) (lf 108862456250376) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131406606491847) (lf 91262015537160) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528306077753) (lf 7305604288900155785236) (lf 66528306077753) (lf 66528306077753)) (node (lf 7379535382582227583000) (lf 9076689890457726533674) (lf 7379535382582227583000) (lf 7379535382582227583000)))) (node (node (node (lf 43433863667727) (lf 8043618172535514284062) (lf 8781596046065551425610) (lf 43433863667727)) (node (lf 16577405111) (lf 747682209196195866) (lf 16577405111) (lf 16577405111)) (node (lf 14564384981) (lf 666609715228344332) (lf 14564384981) (lf 14564384981)) (node (lf 3244315) (lf 747682205102555162) (lf 3244315) (lf 3244315))) (node (node (lf 14429905055) (lf 8043618181331607306286) (lf 14429905055) (lf 14429905055)) (node (lf 4228341815) (lf 108862456250418) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 1071933684510949388) (lf 14967070935) (lf 14967070935)) (node (lf 3162451) (lf 1125991174495322148) (lf 3162451) (lf 3162451))) (node (node (lf 86441664369572614550798350) (lf 9298276008120105762874) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99135164195684672269221896) (lf 639588113840177160) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584210991) (lf 891790796242960398) (lf 7584210991) (lf 7584210991)) (node (lf 6346391609265000529936) (lf 91266444984358) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 846773498580123788) (lf 725164211797442572) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436416017) (lf 945847186716147720) (lf 5436416017) (lf 5436416017)) (node (lf 8255135803) (lf 747678905359712276) (lf 8255135803) (lf 8255135803)) (node (lf 7379409283991684235292) (lf 1071950177588068394) (lf 7379409283991684235292) (lf 7379409283991684235292))))) (node (node (node (node (lf 2751602697) (lf 7379481341585722294300) (lf 1126010965704917042) (lf 2751602697)) (node (lf 8781505959783715651750) (lf 88520215789582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117661972979858) (lf 6979731464) (lf 117661972979858) (lf 117661972979858)) (node (lf 115457138711704186634616894) (lf 945837291111596052) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 792721505079378060) (lf 9371729708147047514152) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16711622809) (lf 141300532297764) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 747674507313201164) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244331) (lf 909811792090644506) (lf 3244331) (lf 3244331))) (node (node (lf 1270064576834273307) (lf 7822257255745224917044) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516145) (lf 115459526115396) (lf 516145) (lf 516145)) (node (lf 1827037) (lf 6272586617472006963214) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 111055641018404) (lf 3285391) (lf 3285391))) (node (node (lf 3691323431) (lf 9371927891819419615318) (lf 3691323431) (lf 3691323431)) (node (lf 42336231399437) (lf 909805195020582920) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731607728) (lf 891790799330131982) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 7527172381168909221904) (lf 1071947978162110502) (lf 7527172381168909221904) (lf 7527172381168909221904)))) (node (node (node (lf 13624500363) (lf 7527172387765978988572) (lf 111057654333508) (lf 13624500363)) (node (lf 16174686383) (lf 1157555955648282638) (lf 16174686383) (lf 16174686383)) (node (lf 990910679573217428) (lf 1107994367903711240) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105585) (lf 9224263830953043476500) (lf 2105585) (lf 2105585))) (node (node (lf 1243022086335823893) (lf 7822320299542938452008) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 138001528610987) (lf 141298384797734) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241869909) (lf 76970377756684) (lf 6241869909) (lf 6241869909)) (node (lf 3522875) (lf 7748524308352129875994) (lf 3522875) (lf 3522875))) (node (node (lf 8043618172539877081226) (lf 9372062981116543303732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515681) (lf 141300532674630) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 945833992576598030) (lf 66528037642281) (lf 66528037642281)) (node (lf 3449251) (lf 115455700910116) (lf 3449251) (lf 3449251))) (node (node (lf 101166882300070) (lf 88520215609352) (lf 101166882300070) (lf 101166882300070)) (node (lf 100949364644900102929465358) (lf 81371645247496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13798732086666477617206) (lf 1107963581578412046) (lf 13798732086666477617206) (lf 13798732086666477617206)) (node (lf 6862900447727854010392) (lf 909820588183814186) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 112711552966797) (lf 6862963501421172195358) (lf 8781560015069509140550) (lf 112711552966797)) (node (lf 64324987297813) (lf 945837291111456788) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 137447141703688) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457297) (lf 84665751076890) (lf 3457297) (lf 3457297))) (node (node (lf 7822230218758660702340) (lf 9298275998224501112872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107757) (lf 1157533967294447658) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 891789699013197836) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 1125984577426096154) (lf 3211591) (lf 3211591))) (node (node (lf 121508719730837) (lf 9150539925943575281722) (lf 121508719730837) (lf 121508719730837)) (node (lf 13826064583) (lf 1157560358258262098) (lf 13826064583) (lf 13826064583)) (node (lf 1974445) (lf 9224119712466432475150) (lf 1974445) (lf 1974445)) (node (lf 3539327) (lf 9224137740059081523238) (lf 3539327) (lf 3539327))) (node (node (lf 102266259726474) (lf 141301337702408) (lf 102266259726474) (lf 102266259726474)) (node (lf 8191291231262545068174) (lf 108856349065224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140754200477912) (lf 8781343814799604269076) (lf 140754200477912) (lf 140754200477912)) (node (lf 8043681219631762702360) (lf 8781559999676346351658) (lf 8043681219631762702360) (lf 8043681219631762702360)))) (node (node (node (lf 783713206245908618) (lf 9371783745845017919518) (lf 1071967769371410506) (lf 783713206245908618)) (node (lf 3825655849) (lf 891801247240732698) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 666609718449569804) (lf 14564368585) (lf 14564368585)) (node (lf 3440925) (lf 747682207518474266) (lf 3440925) (lf 3440925))) (node (node (lf 117659959279768) (lf 9371846805035894243374) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228309023) (lf 115459526115378) (lf 4228309023) (lf 4228309023)) (node (lf 14967038159) (lf 1071933684913651724) (lf 14967038159) (lf 14967038159)) (node (lf 3293523) (lf 909820588183601188) (lf 3293523) (lf 3293523))) (node (node (lf 12819095695) (lf 9371873840927309676616) (lf 12819095695) (lf 12819095695)) (node (lf 14497161414) (lf 76969169485832) (lf 14497161414) (lf 14497161414)) (node (lf 8523735119) (lf 1071934784022134798) (lf 8523735119) (lf 8523735119)) (node (lf 8043492064049366286352) (lf 7453376409769309945894) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 97318524510375) (lf 765700456734605324) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948559) (lf 1107976775717404680) (lf 16174948559) (lf 16174948559)) (node (lf 139105067032763) (lf 7748380189865518874644) (lf 139105067032763) (lf 139105067032763)) (node (lf 7895918118056491204636) (lf 108856349327410) (lf 7895918118056491204636) (lf 7895918118056491204636)))))) (node (node (node (node (node (lf 9799024772) (lf 9371657643955939688476) (lf 7785185330) (lf 9799024772)) (node (lf 131403519221903) (lf 1157540562351046668) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399313) (lf 909820588183601160) (lf 14027399313) (lf 14027399313)) (node (lf 138555311210682) (lf 765693303869227028) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 9346855575561) (lf 8043744273325080887326) (lf 9076870052035007725642) (lf 9346855575561)) (node (lf 3825541145) (lf 88521021751322) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 693631316213841932) (lf 16711884953) (lf 16711884953)) (node (lf 3440927) (lf 765696602404110362) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107194376) (lf 9371873826633658515502) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 10805477426) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 666610814739972110) (lf 17114587295) (lf 17114587295)) (node (lf 3408225) (lf 1125993373518610468) (lf 3408225) (lf 3408225))) (node (node (lf 270361) (lf 9372062992111659581512) (lf 270361) (lf 270361)) (node (lf 6107537483) (lf 1071933684510195720) (lf 6107537483) (lf 6107537483)) (node (lf 132507191861423) (lf 909805195021025294) (lf 132507191861423) (lf 132507191861423)) (node (lf 7822176171160722800656) (lf 9076689888258703278118) (lf 7822176171160722800656) (lf 7822176171160722800656)))) (node (node (node (lf 40134926016521) (lf 9371756723147742019612) (lf 7785480242) (lf 40134926016521)) (node (lf 3288719405) (lf 88520215904270) (lf 3288719405) (lf 3288719405)) (node (lf 64327672045651) (lf 111055641018376) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445881521099733975230) (lf 891794094777991188) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1220755) (lf 8855247895680004816936) (lf 1220755) (lf 1220755)) (node (lf 34638576050203) (lf 141303216980004) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003407855819) (lf 747674510937079820) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162419) (lf 1107970178647736346) (lf 3162419) (lf 3162419))) (node (node (lf 102814874558603) (lf 9150503893848021368884) (lf 102814874558603) (lf 102814874558603)) (node (lf 96718788214909369626001440) (lf 7785185313) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 7748326143371455447054) (lf 1810649) (lf 1810649)) (node (lf 3178869) (lf 909835981346619428) (lf 3178869) (lf 3178869))) (node (node (lf 12215238823) (lf 9372026973210245202010) (lf 12215238823) (lf 12215238823)) (node (lf 121509793849485) (lf 1107963581577674760) (lf 121509793849485) (lf 121509793849485)) (node (lf 1675407239156768852) (lf 8781559984283183562766) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 7822338300747308433424) (lf 1125991174495961126) (lf 7822338300747308433424) (lf 7822338300747308433424)))) (node (node (node (lf 42334217805837) (lf 8043735265026314502172) (lf 115455700910148) (lf 42334217805837)) (node (lf 16174686377) (lf 725164212334313492) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 111058459639816) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 9224281845351552991252) (lf 3416479) (lf 3416479))) (node (node (lf 99516071190675) (lf 7822338313941447966760) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004373065261210) (lf 141298385092646) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369941) (lf 76973598982156) (lf 8389369941) (lf 8389369941)) (node (lf 3440961) (lf 9224263834251578359834) (lf 3440961) (lf 3440961))) (node (node (lf 33537051025421) (lf 9150512902146787754038) (lf 33537051025421) (lf 33537051025421)) (node (lf 9445588753034933305504) (lf 1157540566511796298) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621357445551554600) (lf 1125977980355772430) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375485) (lf 130849669234724) (lf 3375485) (lf 3375485))) (node (node (lf 3154485291) (lf 10804822024) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 84666958954504) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654621749462) (lf 1125977980356427790) (lf 139654621749462) (lf 139654621749462)) (node (lf 7379454317788934766616) (lf 1107978974740906026) (lf 7379454317788934766616) (lf 7379454317788934766616)))) (node (node (node (lf 7527046286980775231620) (lf 7527082316872943042590) (lf 8781596043866528170054) (lf 7527046286980775231620)) (node (lf 12617949332) (lf 88520619098132) (lf 12617949332) (lf 12617949332)) (node (lf 16577650887) (lf 7305550241306580729868) (lf 16577650887) (lf 16577650887)) (node (lf 3293461) (lf 84669374955546) (lf 3293461) (lf 3293461))) (node (node (lf 14429659283) (lf 7527172396562072010796) (lf 14429659283) (lf 14429659283)) (node (lf 16980091067) (lf 93469293838378) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 909804097522712588) (lf 8523604059) (lf 8523604059)) (node (lf 3375437) (lf 91262820859940) (lf 3375437) (lf 3375437))) (node (node (lf 8117414157133615890572) (lf 8855419042361449857082) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964805) (lf 141304022384744) (lf 48933166964805) (lf 48933166964805)) (node (lf 2072749) (lf 7748398200965493506062) (lf 2072749) (lf 2072749)) (node (lf 5829873768000938803216) (lf 91266444836902) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 97318390292621) (lf 10805477384) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 7784923144) (lf 1712209) (lf 1712209)) (node (lf 69827377979483) (lf 81368424153108) (lf 69827377979483) (lf 69827377979483)) (node (lf 9372026936926361485336) (lf 8781596028473365381162) (lf 9372026936926361485336) (lf 9372026936926361485336))))) (node (node (node (node (lf 319497) (lf 7822176177757792567324) (lf 1071965570347876402) (lf 319497)) (node (lf 105015105904783) (lf 1157560353560641548) (lf 105015105904783) (lf 105015105904783)) (node (lf 185823237144659) (lf 93466273333256) (lf 185823237144659) (lf 185823237144659)) (node (lf 114852675792889672658288700) (lf 765693307493105684) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 44531361898505) (lf 9371927861033094037534) (lf 1071972167417921618) (lf 44531361898505)) (node (lf 12416639145) (lf 141298384551972) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 76970377641996) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195173) (lf 765696606027989018) (lf 3195173) (lf 3195173))) (node (node (lf 972878685320454292) (lf 9371909855430677545006) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819292319) (lf 137449758998578) (lf 12819292319) (lf 12819292319)) (node (lf 778273) (lf 666610817155891214) (lf 778273) (lf 778273)) (node (lf 3514795) (lf 115454224252964) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 9371909873022863589454) (lf 1319065) (lf 1319065)) (node (lf 119860593524939) (lf 693632409685573640) (lf 119860593524939) (lf 119860593524939)) (node (lf 131957436039342) (lf 78073110757390) (lf 131957436039342) (lf 131957436039342)) (node (lf 9371720687753653223440) (lf 8781559997477323096102) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 11476770955) (lf 7600896313666168111132) (lf 909835981346619460) (lf 11476770955)) (node (lf 7583703085) (lf 891801246435426318) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610181) (lf 7785185288) (lf 64327403610181) (lf 64327403610181)) (node (lf 1056895) (lf 81371645640724) (lf 1056895) (lf 1056895))) (node (node (lf 1728659) (lf 7379535391378320605224) (lf 1728659) (lf 1728659)) (node (lf 67623924949019) (lf 141304022384676) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029675210) (lf 765688905822715916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309875) (lf 945840589646626842) (lf 3309875) (lf 3309875))) (node (node (lf 120409073901723) (lf 9371873829932193398836) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564833) (lf 141304022384708) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 9076491716680959082510) (lf 1777873) (lf 1777873)) (node (lf 3211639) (lf 1126008766681628708) (lf 3211639) (lf 3211639))) (node (node (lf 57727112241161) (lf 9372063014101892137072) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 81367216062472) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 945833994053369870) (lf 2023543) (lf 2023543)) (node (lf 9150539902853831098384) (lf 945849385739501610) (lf 9150539902853831098384) (lf 9150539902853831098384)))) (node (node (node (lf 112710479093899) (lf 8855419025868775440412) (lf 130849669234756) (lf 112710479093899)) (node (lf 168229171789875) (lf 765700457271476244) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311441748167) (lf 1071972167417741320) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 9076743921558627172372) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235077) (lf 9150539916047970631720) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548349) (lf 1157560355305472038) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 945832893065232396) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 8781596019677272358938) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736230924) (lf 8043681238323460374586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178126521434181) (lf 1157560357721391178) (lf 178126521434181) (lf 178126521434181)) (node (lf 909355) (lf 7305658328797149446158) (lf 909355) (lf 909355)) (node (lf 3473789) (lf 7305676356389798494246) (lf 3473789) (lf 3473789))) (node (node (lf 102816082665643) (lf 10804936712) (lf 102816082665643) (lf 102816082665643)) (node (lf 131406606491851) (lf 1071941381091704840) (lf 131406606491851) (lf 131406606491851)) (node (lf 139654554370230) (lf 6272586620770541846548) (lf 139654554370230) (lf 139654554370230)) (node (lf 7379508360984463310872) (lf 891806191687614506) (lf 7379508360984463310872) (lf 7379508360984463310872)))) (node (node (node (lf 25840603766799) (lf 7527109338470707314718) (lf 1071965570750857286) (lf 25840603766799)) (node (lf 65424633258023) (lf 1157562553120800788) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 5682263784414951669772) (lf 5973385241) (lf 5973385241)) (node (lf 3473689) (lf 1125984577425539098) (lf 3473689) (lf 3473689))) (node (node (lf 12282224787) (lf 7822230230848925761582) (lf 12282224787) (lf 12282224787)) (node (lf 16980091053) (lf 1157562554597195818) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 945832895347048460) (lf 8523604047) (lf 8523604047)) (node (lf 3539277) (lf 91266444738596) (lf 3539277) (lf 3539277))) (node (node (lf 52231030431771) (lf 9150666026733141884986) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729796874309) (lf 141303753916532) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 9076563774274997141518) (lf 1957999) (lf 1957999)) (node (lf 7822122127965194256400) (lf 891803990382641190) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 11611234445) (lf 141304022384648) (lf 11611234445) (lf 11611234445)) (node (lf 7583965261) (lf 91264028819464) (lf 7583965261) (lf 7583965261)) (node (lf 68727731871803) (lf 1071938082556903444) (lf 68727731871803) (lf 68727731871803)) (node (lf 6641539521041959993372) (lf 1071950177185366058) (lf 6641539521041959993372) (lf 6641539521041959993372))))) (node (node (node (node (lf 581671) (lf 8043555121041219354652) (lf 1071967769371164722) (lf 581671)) (node (lf 131404458746023) (lf 1157506477624295438) (lf 131404458746023) (lf 131404458746023)) (node (lf 120410819158163) (lf 108856349179912) (lf 120410819158163) (lf 120410819158163)) (node (lf 2089087) (lf 81368424267796) (lf 2089087) (lf 2089087))) (node (node (lf 82209907429036952849072136) (lf 7600842277067709333544) (lf 1126030756914511976) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 10805084196) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357895706) (lf 1071933684510392332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211559) (lf 9224137733462011756570) (lf 3211559) (lf 3211559))) (node (node (lf 50031738724379) (lf 7379517383576880857140) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 111061479538756) (lf 17114325151) (lf 17114325151)) (node (lf 1056857) (lf 9224038647673139658766) (lf 1056857) (lf 1056857)) (node (lf 3309929) (lf 135247849472036) (lf 3309929) (lf 3309929))) (node (node (lf 160532187643941) (lf 9372062998708729348180) (lf 160532187643941) (lf 160532187643941)) (node (lf 1679437) (lf 78068681129992) (lf 1679437) (lf 1679437)) (node (lf 13577380161131920359472) (lf 7748524301755060109326) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 7379535378184181071888) (lf 8781596026274342125606) (lf 7379535378184181071888) (lf 7379535378184181071888)))) (node (node (node (lf 13624270987) (lf 9150422815860589019164) (lf 108859436351556) (lf 13624270987)) (node (lf 11879702701) (lf 1157540562485264398) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 108858631045128) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105599) (lf 891794097059708948) (lf 2105599) (lf 2105599))) (node (node (lf 46731190542357) (lf 9297996775047603634216) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393259) (lf 1157518573862993958) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224362949183415074970) (lf 765688909446594572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522871) (lf 1107970178647883802) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539944263826) (lf 9371900851529957670964) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1548449) (lf 141300532576326) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 78069889269774) (lf 1712289) (lf 1712289)) (node (lf 3342711) (lf 111058459639844) (lf 3342711) (lf 3342711))) (node (node (lf 89462576903014139050622984) (lf 88520082333708) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 61029271330887) (lf 945837291111350280) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826975031351) (lf 9224317870850037137422) (lf 69826975031351) (lf 69826975031351)) (node (lf 7379400274593406222360) (lf 1107978974740758570) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 112711552868493) (lf 9372026939125384740892) (lf 1126035154961088580) (lf 112711552868493)) (node (lf 29140480991253) (lf 88520618704916) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577667287) (lf 7785480200) (lf 16577667287) (lf 16577667287)) (node (lf 3293453) (lf 9224443974938138624020) (lf 3293453) (lf 3293453))) (node (node (lf 6641530511650192507012) (lf 9150666016837537234984) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074909) (lf 93469293445162) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 1107962482066489356) (lf 14832853149) (lf 14832853149)) (node (lf 3260741) (lf 1071941381092343834) (lf 3260741) (lf 3260741))) (node (node (lf 103914386186381) (lf 8043699252721969889338) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762757857351) (lf 115456506216481) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1630370142699995178) (lf 8781397854696597929998) (lf 1630370142699995178) (lf 1630370142699995178)) (node (lf 3383707) (lf 8781415882289246978086) (lf 3383707) (lf 3383707))) (node (node (lf 102266259734699) (lf 141300532297736) (lf 102266259734699) (lf 102266259734699)) (node (lf 122609439662223) (lf 93461307228168) (lf 122609439662223) (lf 122609439662223)) (node (lf 113643749955258445950812216) (lf 7453178241490100633620) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 8043618169236979400728) (lf 9224263843047671382058) (lf 8043618169236979400728) (lf 8043618169236979400728)))) (node (node (node (lf 113811198713999) (lf 8855274911780210950174) (lf 945866980207509578) (lf 113811198713999)) (node (lf 12819292327) (lf 765700457674129434) (lf 12819292327) (lf 12819292327)) (node (lf 14564384969) (lf 7748299120674179547148) (lf 14564384969) (lf 14564384969)) (node (lf 3293467) (lf 7305658335394219212826) (lf 3293467) (lf 3293467))) (node (node (lf 100066162573458) (lf 7600959373956556062766) (lf 100066162573458) (lf 100066162573458)) (node (lf 4228341807) (lf 141300532297778) (lf 4228341807) (lf 4228341807)) (node (lf 14967070927) (lf 76973599424524) (lf 14967070927) (lf 14967070927)) (node (lf 3195219) (lf 93461844148260) (lf 3195219) (lf 3195219))) (node (node (lf 10551960982613844549646) (lf 9372062984415078187066) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 118761216090310) (lf 76968229961736) (lf 118761216090310) (lf 118761216090310)) (node (lf 69826572574799) (lf 909805195020877838) (lf 69826572574799) (lf 69826572574799)) (node (lf 6862900443329807499280) (lf 1071947978161815590) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 1433647) (lf 747674506507853836) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 91266444738568) (lf 7583965201) (lf 7583965201)) (node (lf 13946306041455445753914) (lf 747678906567671828) (lf 13946306041455445753914) (lf 13946306041455445753914)) (node (lf 7526983236581629083676) (lf 9076870034442821681194) (lf 7526983236581629083676) (lf 7526983236581629083676))))) (node (node (node (node (lf 2751668233) (lf 8043564128240474112028) (lf 115455700910130) (lf 2751668233)) (node (lf 8781442908838841073806) (lf 141296773922830) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119860996235410) (lf 130849266089992) (lf 119860996235410) (lf 119860996235410)) (node (lf 115457138711704186097745982) (lf 81370840186900) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 936836693155233932) (lf 6715425583125804515368) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1531963) (lf 141300800765988) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 747674508521160716) (lf 138003542139083) (lf 138003542139083)) (node (lf 3391789) (lf 945840589646479386) (lf 3391789) (lf 3391789))) (node (node (lf 1270064576834289691) (lf 8043618184630142189620) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 499769) (lf 141301337702468) (lf 499769) (lf 499769)) (node (lf 1827033) (lf 693632411296284686) (lf 1827033) (lf 1827033)) (node (lf 3457393) (lf 115454224400420) (lf 3457393) (lf 3457393))) (node (node (lf 1324087980348211239) (lf 9150666042126304673878) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12249052440094493458444) (lf 945833992576417800) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727597867093) (lf 9076689875064563744782) (lf 68727597867093) (lf 68727597867093)) (node (lf 7600959357463881646096) (lf 91267250585638) (lf 7600959357463881646096) (lf 7600959357463881646096)))) (node (node (node (lf 1155085) (lf 8043681221830785957916) (lf 1071967769371164740) (lf 1155085)) (node (lf 11879686313) (lf 88520216444942) (lf 11879686313) (lf 11879686313)) (node (lf 990910679573217428) (lf 1126008766681628680) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3187075) (lf 7748542319452104507412) (lf 3187075) (lf 3187075))) (node (node (lf 1243039678521868309) (lf 8855337967672552390696) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 138001528610971) (lf 1157533967026012198) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869901) (lf 891789696731332620) (lf 6241869901) (lf 6241869901)) (node (lf 3211583) (lf 891797395594592282) (lf 3211583) (lf 3211583))) (node (node (lf 1286173) (lf 9372080995515052818484) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 1107994370789785670) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 78072305188878) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539321) (lf 115456506216484) (lf 3539321) (lf 3539321))) (node (node (lf 11812544678) (lf 141296773742600) (lf 11812544678) (lf 11812544678)) (node (lf 114912858300615) (lf 84664811470856) (lf 114912858300615) (lf 114912858300615)) (node (lf 1684415537855774774) (lf 1125977980356329486) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 7379409281792660979736) (lf 945849385739649066) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 6346382602072256233604) (lf 8043555122140730982430) (lf 909835984165224518) (lf 6346382602072256233604)) (node (lf 103366442524820) (lf 945844442366623764) (lf 103366442524820) (lf 103366442524820)) (node (lf 14430134471) (lf 639588115316588556) (lf 14430134471) (lf 14430134471)) (node (lf 3490065) (lf 84666959036442) (lf 3490065) (lf 3490065))) (node (node (lf 7822230220957683957892) (lf 9372062974519473537064) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107741) (lf 1157536166317735978) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 8781541968785162420236) (lf 14832738461) (lf 14832738461)) (node (lf 3424585) (lf 1071941381495046170) (lf 3424585) (lf 3424585))) (node (node (lf 6936696433977169445004) (lf 9298113878533520130106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14362935495) (lf 1157562557281550418) (lf 14362935495) (lf 14362935495)) (node (lf 16980517069) (lf 765690005334343694) (lf 16980517069) (lf 16980517069)) (node (lf 6420151563962208682000) (lf 91264028917798) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 1417261) (lf 10805379080) (lf 1417261) (lf 1417261)) (node (lf 8781587041621250719886) (lf 111055640756232) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153058410315055288) (lf 693635714260353044) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 8855337958876459368472) (lf 909820591002435626) (lf 8855337958876459368472) (lf 8855337958876459368472)))) (node (node (node (lf 927828394321764490) (lf 7600959365160463040542) (lf 111058459885642) (lf 927828394321764490)) (node (lf 3825655833) (lf 909815645750247450) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 6125012663782550487052) (lf 16711885013) (lf 16711885013)) (node (lf 3473693) (lf 8781397861293667696666) (lf 3473693) (lf 3473693))) (node (node (lf 117659959279762) (lf 7896134300734210031662) (lf 117659959279762) (lf 117659959279762)) (node (lf 4228243487) (lf 141301337702450) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 666610812592488462) (lf 17114587351) (lf 17114587351)) (node (lf 3342675) (lf 945849385739436068) (lf 3342675) (lf 3342675))) (node (node (lf 8191210140627843104910) (lf 9371909869724328706120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118761216090310) (lf 76970377445384) (lf 118761216090310) (lf 118761216090310)) (node (lf 8523735087) (lf 78073110609934) (lf 8523735087) (lf 8523735087)) (node (lf 6420223621556246741008) (lf 7748524314949199642662) (lf 6420223621556246741008) (lf 6420223621556246741008))) (node (node (lf 97318524510351) (lf 88520081686540) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 1125991174495322120) (lf 14027448465) (lf 14027448465)) (node (lf 140204578660539) (lf 747678908983590932) (lf 140204578660539) (lf 140204578660539)) (node (lf 8043492070646436053020) (lf 111055641018418) (lf 8043492070646436053020) (lf 8043492070646436053020)))))))
set_option maxRecDepth 524288 in
private def p27273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39e0c381070132038e336873d0cb503564ca80d51275031601f80c5225e18f431b8639136218b400390e1009a02cc42b8185099e0b7c88e86810c9a1d4430980d18c7218dc31e89b10c7626bc2cf85a1132a034449d40c58c7a18dc31c89b10c7626bc31680e3018a039c07280af015a224442b89a11232173423685b505020bf45458b5d161a045408990ad12e6175c877864f8e7e09c432786b6a1c344bc01f863d0c6e0d1419c8331000e00bc015802d006201348708857112244c489a891901da268427691330c7218dc31e89b105be133c0c2862d06720cc40a686790d02194c32686830ea205cc30782f90bc60b244b951358c7218dc31e89b105be133c0c2862d0a56148c17e9135029a19e434086530c9a1a0c3a881730c1e13a42f184b5134d44d631b863d06720cc4899c113058625ca359c7570d6544c631b863d0c7226c431d89af067e0ce42d08263127544be2988345067e002408740c58a560d1419c80c5015a058a026c6390c7a013c026856c8ce31c3c338512d806e001a895c2790b91447616f814ea1f302ac20e49d38b4243e2413c82713a5446e31e8637223614ec88e511b8c7a18dc88d8982a253146c32ec66d0e7a1c22325c64b0cb92c563ab8682825b04b400349d3962a2c8c1b689d2a24f041c33d814e8e5f1d0c397468d881e1a3412651238c7618dc8915125805a4382891c4670b8d4486207911986aa0d3a413c82706e6446288fc0a50f6144762a088daa23714f4462511986d62cda88bc63d0c7618dc4d787e711b6260c2a0802913c143162d090c4a22b25241a6511386a225264a481968cc3193c330511186860cfc0e1510f805a2532886c535068a0d0c052510b8c060b0403c510984de2462883c34d220b25240ca467b8cf61d2c335471f8c961c7a4ebc63b0c6e1722413c9d713a60da44f040b9817202dc4135103805e001a880c0b3088943fe05590fd8012001a4a6c0ad000d252e0188006928700ec00349198c6e18ec4a58639129a0cfc19c894312322d9287dc23507ee165a87cc2d90c2543de3a58748a1eb0d4436d86450331292e00b8a4a92931a4c36cc7050db1250e31b863d129218ec4a5853b21d2250a339c64f0ce543c655590f114d124662d08261123143ce29583450672059c0548164a1e3095c58450ef86720cc403c82c6a1db00cc09e50eb82f204d2874c5350a620e02873c6390c6e18042558078a1cb117c1b050e38066001a40cc25d033104ae184812b02fd204640882d505a22062408c81105ba20e21bcc40106f14386198852302fd049e0938123000d437e175818d019204940b150d9831a135c86c50dd831a0b941828346a1b7107425850d989ee14e209cc47d087d04de09c8005026d435e26c83ac90ff1b14193486190fe01cc038886090ff21fc03788f6a1ab193c388473b8c921cea869c6c50d3f1d2c34f470d8c9a1c3428d46ed8e1e1bb2350c6a10e421d3a3aac7570ea93d067a084911e752b5608f86f90ceb1cc433a4a9795322a5c1a34a4d85d20982525ca4b149a0d1a55bcad515a60d1a559cab3156e0d1a468c3050585233e31085ce8d731d5c35c48b38e9619ea457c3270e3e1c8436447458e621d12378c7570de11a5631e863b116a22bc29d88b280f301e431e863b0c7218dc19c8331119e180430190a70b1a171c2e48489053e0b0c223826b04261a5444f8013146d233e03c819b0c7a18e431b833f06720cc413d858b0b1a180430182c30426148c198834502fe01e429588d1119e12c2468c5350a46129c05783dd08be03fa467c3cb14611b8e31e86370b151b7636e87430ded1a560098a288c7f1cc437140798c7218dc30080790c7e233a322c6450d29233e57f8af3033618ec31c85310a560d0c19f833908762c242148a9504c22c040de81ad114a23442d088cea1a30e5c1a850cf8852433620890cb86a2432636886f48cc71d0433150c782820472856c5a10b3e257e127895d8d1a104237ec7050df91bee38e86fa8c83190437d8412922f029c00346438c7618e44ae85a112bd18fe03c84890c7618e431b8603053e18fc135826f0b922d7448b84110dfa2dbc55686430d5e42da44fc41304a21a3637e87050d5d18fe31d863704a21a9c357863f0c861a3437e90ad0826227c22385c6a15b2d6c5508b53115b09640d68196913f094435786430dfa1044209819b06620cfc13d8917033618ec31b8343067e0ce413081bd113e42b445585b11159227e19f8343033606f42148a99215e096444f491796de10a4596407983360cfc19884a7214e09ec8638079122e005c598491783360cc419f827b0a6a14c419c854d16d62ce41378b6904c22c941bb8aa716c209641b48916a18f2c142a68afaa18b02e453450c38282030a518c013002e28c2860c26f04a142fe12c90b7217b066485dc6a721731d0434650b784b2093a85ac71d0d5942ce2a6854f15bd24562db8914a16316d44c950aba1560d32372c7050dc942be54c81ad164542b655581ad16c9235e31e863b0c6e237c46b8579113542ae37086d18e821b42854c63b0c6e11742e340798a6a14c42918345067e02bc22f841d06c203ec07f83e100f2001c067810ea14f18ec31b90a588c2171a851c02b000d42863a186dc8d3b1cc434e46978e861a5a84fc63d0c6e08342c6509d86860cfc84dc1a10379) (q (ReplayFast.packedGroup 6 0x22be85d824e90ab05e407c885500f9224631d8637009a26ac29e88d48f3f1e7c52248578c7a18e402689a50bd2259a340c63d0c6e1a02363c6390c6e1b1c34189650bce258a363c6390c6e1b1c4b04855a25e44323d8c63d0c761ec241dc57913211cfe31e86370e7e23fa40dc63b0c6e01344d1853b12fd16ce4a285b31319201e2d9889e8d2b1dcc31e863b0d8a17a434a896f0a822542362c63d0c7618e436247738c7618dc026911b0ee614fc4c347e78a7a14fc47d47b1922222642a088f88f3f0cc419f827b147a288c5218a290c3244222f8c0ad02f203fa16cc5ed0be20b623c9ca3114451e3e46488cb0a7622ea3b9c63b0c6e446c46f437d8c7618dc1be47498c7a18ec48289030a7623da39fc98f0af2262a1bec37d0e7e16cc2d888f08e7f18dc31d837d123216d4487473982f20212363c99b0bd22672362c9ad11b215044c046838be617bc16c458186d20d322bdc5810af60132039c0730efa01d43c9407380e201cc431468191ee25f42bc89788cbf21843cf465d804a08b402080e68813034c176816686fb23cc48a890c8493102412480a286f70dec297837c8ca71004269853882cf06340b340e185be184206dc0e10006036a323c189008613340a7462d830a0b6c020814e8bb70a2c239851b0cba040a2ebc20b03b9165e882834e89db0024887446d8012440a16cc6390c6e18ec4d9804d05b214f488888e085b32d9455286390c6e0cfc19c82611602096449f4289948228ec2e98a4283730a240dc4285816e1324336426d8e46089e387865e83a708d41fb809482e300c448b412788be03e2075c75101d31c3c34040c5818a215441d8119100d0316062887d022a25b206ac3cd0729034629e8289019b22bc2cb40c7809a18ec31b89770a7a22e2062c1170226223a044c0890ee6011c3c740898086011440d404d809a18dc31e8089141a43a4062898281130ce4026852b068a18dc31e808910ae059c31c89b10c7626bc2cf85a101a9031631b863d0a6a0d0c1a2804d014a1ec429583390112215c0b290f302ce27a401280870fce290406590e28173105421e40898c7218dc31e89b1099e0224323862d0c7626bc3a489d3151624ea047c03d000d023601a8006811700cc4a640898c6e18f40c2863b135e19ac044893b01161f9c239828b020602cc50b408b809a18dc31e8535068a0d0c88f86370c7618f44d780c5134211b438386850c7226c42678185009a18b4046831b05022464074889109da146c0bb808f011626ea046c7390c6e18f4044893b0c7626bc06289a108da02e438386c50d0a18e44d882df099e0614026862d06720cc4193808d018e034406685d70b6a24640748891000e13b417f82f90a36244c4b981d3058604440938171011e26ea05cc63d0c6e02e2062c6370c7a1b1431c89b105be0614026863b135e18b429a8345068603ac076889112320a0417e8327014a1ec405cc2312222236a046c531068a0cfc08740898d8a1a1433586390c6e18f44d882df030a013431d89af0c5a14d41a28343050a02e43f380c50a1611b44d080eb01da224448c82fd064e05dc03580a10f62023431e8637063a02240bb80eb1121023631b863d0c7626bc062846d1342142c33580b90fce0a1436286850c7226c416f8185009a18b407580ed1122246417e832702ee02344dd41278e0e1a1431c86370c7a26c42678185009a18ec4d7862d0a6a0d141a185b5123203a444884ed0a3605c4035808b01421ec2062c6370c7618f44d782850c7226c42d0862d0e72176c31b863b0c7a26bc1a1833f21d2070c88d40b9850a061423980b50205013631c86370c7a26c431d89af007e03143f3818708e60a2c113893b132a09b431b863d0172224406287e7030e14ac1a28339009a058c088802d024e0b6400389730e8e049417c8653134e1a0c2748172809b09b4026891685b318e431b863d136218ec4d782271276168416c826d0c5a00b4093800712e604944d384c10bde183a34dc187099e02d488e46498e421a6a113c22721d21922336c187224d19260629116844f18dc31e80b911221cfc31d89af018a1f9c1458473030e18e44d8862d067e285c0598a4d11d60b74053810301ee19b40d0864912261b1c17f8227064d285e19f833904bd270e19381050d8e1ade39e866c84db18dc31e80c50fce002431c86370c7a26c431d89af0a6214ac19f83390d6d02e6534863d0c6e18e44d8863b135e0cfc19c80b901de001c004825f1276168487840b98c6e18ec2e4891914d218dc31d863d135e03143f3828b08e6061c01f8639136214ac1a2833f067202e4003800904be24ec1368163132b215c26780b5223a19ec081426d8c7218dc31e89b1067229a405c800700120cfc12f893b05b2265431d89af018a1f9c1458473030e18b429a8345068605e405187b114d6040c5298a17138619b4136808d0c921b1c1934a6b8c7a18dc53480b9000e0ce4004833f04be24ec06287e70c7202d442b805900b615b2534c345005644924cacb0d0c7a18dc19f83390012097c5568a6b04ae24ea05cc6370c7a03143f386390c6e18f44d8863b135e14c42958345067e0ce405380af015a098c21f81631276265405c85a114d12a2e19f833904c11cfe0628343067e06ec87491168d6f11141348995218a24ea326d0d3064d173631e86370b19) (ReplayFast.packedGroup 6 0x3c5cc490d9dd600445ea48ff801a2fba47dc2590499238676180151a59236e13588d583520692466c5d30b5523262e9825b0b5521560c7818b01f120ee0bc807c90373afc00a8d28857f0ae415f475784b6093215fc2bf068d1d2e311858a8e871ac41264741836a065239ec6fd0d251cc610c81a28e530f641ae472784ae1c72346c42d04b61a32390c2590e3b42f4126471b8852103a389c70d0eb51c461b1835c8e1f174c21685aa8e17432c20747058922104a119c23b0145034611980d08cbb0fd432e45db830e176a142c46f05091b3e02988da81c318c407046c1830a44722ecc6330bb105360c2814c829706140a5414f830a053a30ec62f0c39187e317861e8127062404940998312026204ac1890129041e0c381068207061c0814105830e0412307c6310c1d184e31886128c2318c430845958c6a165235ec6cf0d791a9636786a48d171c3c34546b18d821ac2334c6c10cd119de38286768ccf1c1433346578e0a195a379c7210de51bae39086ea8e031cf438046df8e7a1b7a374c74b0dd100663ab80188e071d5c38147098e3a1ca2332c71d0cc91956398865486071d0c18147078e861c4a365c7410e4d155e38d85568a371c4428d46c98e16146a35fc7090a351946383851a864f1b2c19344098d920c9a181c6bf06050066328801882e7060c0b94175830605d204bc189012d05de0c1817680b3016420441d38312074a403c63521f50de623e83788257062c09547e78802435a052c1910149027e0c8809e813b064404e40a38322028a0b1c18d02c502860c880a082c306340b0415f831a057a0b2c18d02c9167631e859c821f063c08745e18c761782315c6370c55177e31d85de8bbb18ec2ee417f831605fa314c6370c51189e31b86268c2b18e430a4793805e244a124c19104911e3e26b90de8e7f00f41ca473980a62b7234cc73d0d311b36193851b21aa1b32361c6c3064d1ab619386cf0d99175e0bc807e8b6f02b447043e587b20d821efc0330e7108961f2852107bd087e10f832d044916ce87e8268877309ec2f8413180222792029c79300a62ce409883b90c6e18e430084a70b650dfe14f81df03b504c647f8053157e18ec31b912b00a60dfc29185350f260f8c59c8b3711fe2afc2988b4108d204c42bec57d0ae601322d9c54d16610ee602987931672152c5a1437f91fe014c55f820b034606a4482826b006a2bdc1d981d9053e077c12886ad0e3a1a440ca8a9c80a718ec31b8053214a0dfa1d9c0350bad0dfe02988ff0c7618e431b837f11e218042e485c7053e1224135844704f22aec44f8ac486ff014c31d863722560dfc47f88c886ff014c14488ff0f262b242a58ad0851309e448240538c7218dc1d98289119a0a241d9803d00a623fc19c833115a2235416381dd041616da144c5b3122a1e4c3c785b3100e14c429184690c7a18ec1bf83b9146e290c226881b0aee0a244cf437f8f261e3c2d9873f100e148c29884690fce04c629a853106fe04c23c7c7930a4614d41f185b38b661cfa3a4d11103451cfe47f801113950ece47f83b30b66004400a89be8d8f070c0d24131826218f431d878f0d8e068439f87490b6220ea2dbc015148916ce1a1833f12190ece3c98ac903ab153456041318b6e18ec31b85b280a71e4c29a852306720cc42f1813103aa014c01e890f07651b1e31d8637009a264c29d897c876723fc29a853106860cfc56388fb159d014e0ea88ff0f2614d429183db12221b1c1d980350416241447580ef00a51b1e47f81d50a6a1e4c29183db1222178c19c8331058e1b1c1d9c3b310aa245600a8a3a90ab215431d86370a6a14c402689930a760dfc4be491383de076a1d9c3b3076228ca488c63b0c6e2b1c5678ac10c320ec44c985d31599075609885e311fe1e4c29a852306720cc456481d5007a243e46a82c703ba076c10583e30ad20e4246ac03d0f2614d42918343067e23541f1890d84160d160e181a283ab1e4c47b4053868a14d41a1820b010207540038053014904c62a58130903718dc29a8531131e0ee451d83771035215630c87e7802a290a363c03904161ce2098c5310a4611a42f188ff0f262b245aa8b0516d61f9c363803d026207741058807802a28f2098c03d0f262c1429a852306720cc414f82c7026209ac44f80ad0912001c1ca83e304162152098c03d0f2614d4291890507c60e54098812f01fd1b1e5aa85e30c7618dc2958523095e2d2c363848f053e2664403899c920b082c0d348ff8c7218dc47f801722162d0a44dc89b00f123fe3c980170a962ce247dc619037a0ddc3b948f78a9615445a548f3858223c631c86370c0523ae01a808491c305e487648df8c7218dc256860091930054511489b8c7218dc160889b0c091e4e84f86370c7a163410987930026232246dcadd15c60da456c45b78c7618dc2db90b1123116de2d885b7128d23662e985ba8f1f18f43c788d90a8214f44bc48d98c7a18ec4c8853f12f523562548394919b129c30047338e3a1cca465c63d0c76225c482853d120522ee0098ac6917318ec31b857b03f62b1c5678ad10c3201344c9853d1199226e25680788b6716cc4c747e791722daa3d8c63b0f611e3e31e863b0f1d0ece45d83b316711ec63d887e7113614ec44a48c9802a2afa45dc3b507722cc245ccb39089a2d521d9c3b31695))) (q (q (ReplayFast.packedGroup 6 0x4c631c86370c0101e6029889b159a01341058b2b03a21cfc1b083970912129c223834d16b6190436b404d8b9a013403c8b690a9e2ba203cc04d0262173431d863703f6071c1dc807915ca2dac34090a90b8e2d542238429081e1bd485c86d10f62065203cc1c7009a01e431c86370672153c2a58aeb15de275c30188df11a11ec60fd813100f2071c1dc863d0c720d0c19f83390662077c0f1856d072e0ea41a88a0f085242a450243b9a2462cb20e3c04d0b9a071c592854f15b1071e0fd804d00f204c42e683b915ca2d8434085d30c7618e431b85310a56154c5b68601094e12245aa843b085224243a481c70d2606521dcc04d00f218ec31c86370a6214ac2a7854b15de2b8c30084a70ba610ec5708429132e15fc48441fb809a1734553854f1521013603c813106860cfc19c8331007a07642b483930772013454b8aab03f60df62a58aae83f7122401e81dd053e226c2538a95151e2a840d3874904d61abc128404d877201e401e813103b215a41c98391079a18ec31b8343067e0cc40268a410f62171c5b781fb068a09ea0fdc1a706fa07ec56647b196ca0f34520803d06860cfc223835908be227413581a7037a2b340fd87b0913b12240ee829f16b6227c584404d8a6a04c403c803d03b215a41c883cd072612240ef81dd053e14c42958523009a2c8c51588b9032a1a3c383872f0026227455e835f034e111c13588d9165a42a458f889f15e522e60d490af03462af244ec63b0c6e0d8c1ac85490b8e174c596404d80f200f40ec85690726077419c8331009a129c25482c69133108c4c1404d877201e401e813103b215a41c985310a5610ec24481d903be226421487490d260664129889d0afe15d4026489d8c7618e4461489996a607640ef8899032a06a40d681a315891d2637e86d90e91226634890b503ba0a7c44bd0b715fd1e7e214840c877301e401e813103b215a41c9848903be17345928aa716c22da434081950d1e1a4c38386d90dfa0ee45aa8749885215ee1a7899108190ee68548b6b0ba60ee42a440798b9a18f431c85350a5642b40ea83ad0ada077c03c8a0916962c945538b61073a1a040ca86930db20d341dcc37313c901e685681d50e9201e20eac1ef005e076203cc8970af642b40988343067e06f42e685350a6214ac29183ad07720f843cf81d503f601e45228a331456286c4f984b5092a0e744c4479f94c2448c45c879e877318ec31b833f066200d40ee88990b8e0ee444e807903a9227619c8331058d226631c86370a56148c44c845f0962180447b4899806a0d0c29a80a51075225e09890ad0b9a14d41a18897006a07640f78899075e0294040489986860cfc0de88990a9a2d2244cc63b0c6e1ec446583590b8e22642a68b4f15822d342e981ad11ad22662a68a9e912f0d0c19f81bd0a6a148c1f08897153e287c55283b51195225e44b863d0c6e226448385711205226644c81ad15820ed4511489996920ed451d48978c7a18dc44e88990aee225a856d0b30b9a2d2c2aa8ae48d0317343408b6081eb03d40424b39a1ee1942545c38106bd23de2a688f716a1298601c82c103b927865688b7304de2c424e5c429086629824bcc46706c1242e233835e91fb43a44bc48f984b2174c21489329187242448585a111dd1d6607a80828af31c7c3ac4131918614c429a83770b9a148c09883db104e15e2462cb43165e0da45b348c38b9a014c57281310aaa2d2a340c1ad0352068c56441f980620ea41c8413183f21734298853506ee209c09885798c7a18dc340857b11f215dc47e413182622ce20fcc5230a6a17341f180530a620ddc2bc9111034622fc5478aa5154e2a440fc87b0917f22fc4f081ad139522fe0d581b5158d15e6298853506ee18f431c863b0c6e0f4c88888271516225446288c1118622fc45085790b422da24f4cb65036a27a20e8c63d0c7215b41a183310dc60e440e88220a14b16243154b4182c2059417580dc966f01ec598421f843e088411c81a496630c4c0bf4b0d8532043a516c47d08ea0d6a515ca2b145a14e2449c4ab0162107a3e5cf8500222fea2a2c5d30a891e2e3c587cb0046224a580c08515ef01fc11d80a495bb003c6124acf801e2f1a55fc36306bd2aee73b801117812ab67b0801117d9267600b899c953b003c5ba4a6b84d60692534c0111745294e0078c38949b403c521c011183d28f62238423083928de74082ab1ed528c625580b1084128a600b8cca942f003c61d4a0785d208dc1a34a05940e28141a34a0d8ba615224e9c00f182d26fe137819e937710a42d649b384de09322d4c5d30b5126c623480f8935f319c4d6c00d170126ae632800d16fd269e2148e02934b00445fc49a381ee11ec23449a180222fba4cfc00f186926760078bc893370ff41ae4999827e012a4cac00d17e1264e207899186c6111c1af498f84f603da4c6c0111921262e00a8b90929b00444a6498388be10724c0c45f084101a6034800100c925fe14985de92fb004460d497b802e3ca24bcc45f06bd25de0078be492e702ac21c841e92df3dfc4b6c01117e9128e24d84a30a71259667f8963801a2eaa4b0c01117b525460ab8132929b003469c494780222f924a2c42d206d056609a818d02b214e249fc42d081d24ee14586cc9233005c61c491580222de2489c68b064d24460078bdc921f) (ReplayFast.packedGroup 6 0x1a5637e872a8d1b1cf420846838d62093a321c949069d1906180861e8c7b10a4385463b84d6111c34646399082220c08989568c6f02c425581348bcb1fac42f811710b9175e16081da8b9b1c1c397854911b616ea2bcc0330bad14fe233827a8a6b25ac08988528a63068407b452b805e018a291c03503b10df6248841086971cec35f434388520d3a19fd0b504990ce60048916866300dc04242d9807612a41c941c78bce21f20dec03d03b504c601e81dc80f31b641a740538b5e1872026c04d00f22d240298b1906e62762026c37d06860cfc29a805306720cc40268a9706e62722026c04d072e04c2026c0530a6a0d0c19f8523213e06f429583630ee6013431e863b0c7215b40e381cf0bca1a542f4853f0a7622d2098c523213e154409882d90af22af42988b2e85b32b342988b7082630b641a5852307b20ebc37085cd0712291424481308b9b148c84f82d906960ebc3708389091204c40098ad08af3014c29a8343067e148c84f81bd0a5642e436883510b4a22fc0cb453585b20d2c29183d914761554571909f1175148e29a82d9069601e429183e1009a0df4105854d0aa22db45648531a1ce14c2295c3630c7618e4362853f0a7623721a5c71100a50b66413805283a309740cb40c783c62062029c053018e2b8c03c85551691031e0298079169215342a88b6116ce427c29890e7158d014e03c804d0c7618dc16c857900a642a42e6813103a21e4c1a585c70b92111c84e80c716a22d7c5978a1308520e741a690c9081d0d2e2bc81d100f20b642e68131009a18ec31b8b710d0617220e8c57900f20b642e6813106720cc416382d90c6e18ec31e86390af201340e785c7088e01e42b685350a560eb40298397215213b40e88aff15e62c244e5870a83a301e416c857900a642a402681cf0c6e18ec31e86390b8e111c2e4826b0ada14d429583ad09da19041cb829f0b9a04c412886af0d4e1b6485c834b03a22aaa1a5c643163e272c1a54643913e1a342478a6e8c832bec5a68b470d1a296a2e6c053215214ac29184af11e612c22bcc2d900f215e42e6864115be23c403c855316a1190616c85790b9a23c4026864313ae1904341d09d018d190e16c85790b9a23c403c852b0a46429c25745cd80f218ec31c863706720cc414f82c5058618042e385c9091212ac223826b113e2d1c2aa8ae08af301e41a1833f06720cc457d8555156d0b6616c85cd081614c42bc837d8aaa153457286e3009a0df4512800d13990df61a1833f06720cc410c837c8bcb190c02642d98bca0b642bc804d0aaa2bbc321d09f04262b440098a448bcb0b6403c88f716d9173616c85cd16e20b642e685790bca19062aa8aee8bcb0b642e68aaf16e6174c31d8343067e0ce41988b1104c209642f28ad113c206f413d81ad1155179631d863d127218dc49e8079009a14d4291909f04162db41f085771259173631d8343067e0ce42e68b5d16b6174c550826115fe09644ee81c3036a22a22e6c57921ce1734566855515d2427c2a68b688b9b439c2e686370c72180c19c83310c0212ac16145cd8c6e18e430084890c060a7c0e383970c7a18dc2a685cd0b16427c1d78abd21560e222e6caa7164a2c141a685b98db61ac485b457980f22c6416c8b51169e18e431b8339066215e45a386030c0212ac54f8b4d0b721b641a68397038e0b0a2dcc5d300f21c5c2a481b513b115e603c8b19153e16e436d86b115f618e431b8579053e180a2dcc079069e10a45a6457980f242dc5a6453180f214d42958523038e04c41d684b107730b043c940c78772031c341889085b343a416c43b98c7a18ec31c83b90d06179c4b889750a7a22da1dcc63910ae0ee429e88d30bd222c21dcc63b0c7226a42f4896886fb2acc1ec80170e710b6616c80790c7618e431b8551169e174c4c285e5130d0b6603c8551169907ee2bc859480f301e4029837d05b207ec37183b885b31b3c2a988c483f701e4029833906620df416285310a6a0ddc31c863703f60b644aa85e512a507ee1dc83d300f2014c1be81fa877301e402983b90a96154c57243b980f2014c1be8aef0a9e2db21bec339066223c446f82c280f30ee41be8b2500f2152c597457d8ba616e203cc07906fa2a641dc8b250c7a18dc19f83390a9e15f456c81c702620e2c1308af304b224ac2b8892e86fb01e4320803d11fa0df41ae836107221cfc1b18447072e15a4244834d03b61b6c36b829f0d621bec3cf889715410df6295853100f223f421d8641007a01341dc889d03be15a40e781c70726122444d84290e921a4c1be81990c860b642e6489d877214ac298807911fa10ec31e86390ada0e2c0989123067e0ce4130863b06fa22742a58b6116aa2dac47c8b04913b18ec5af8b6716e623e4588489b96aa152c5af437d86fa2a9a3d8c4450839190603c804d07720d0c1988221006e0f341ae836107220e541b18447072e12241a686d70df61e7c8728b550a9e2b822e6cb670e8227ba1dcc63d0c6e0f2c2c5407980f2173432083cb07711a061b1890a83a318f431c81d10ada077c4f481948c8301e4029855315d1173603c86e30773152c5b441fb948a00545a1407996e218f431b807915d2153c5b4858b07a60f2c5208015167907465958397069901e60298131038e0e2c1ae836300f1071e026863d0c7218dc2b681cf0c05)) (q (ReplayFast.packedGroup 6 0x5cc52384f3026603ac3d241758322062c3bc818d0eda0cbc089879701d61e94279800d02ed052e342868711661adc0a7831f020503ae2e284f881770c6418d80938cf6053a00ec19103161de40c6876d026a1e8c08a8a4680331f4c00480191382006c3e980090006062c0c6818f0f6e1efc00e81150fba024c26487d30012006452b801d0222063c0c587bf031a1edc08a81130faa03ac3ee814b02ea17f405d87e10ea203a436041758fa600640c7818d0f6e062c3df801d022a1f7408881130faa03ac0008337065e0b240c8852d075201920a5c33d066e14b40c7842904d2297c3e784a70b4a18543f040eb831e1f740c687b70a4a14b425a85e30bfa1f8436082df01d500760c7818d0f6e1f4c0048019000600040c58a47026a024c264801c8127063c0c587db017203e200ec18b031a000c00087d3001200645238135003a12ac19e83370a5a063c04982690c2a1f3c2d287e0812700640c7818d0f6e052c33f864b0cfa1c0433c8b15003a102c0c587bf086a142c28a809302ea0c7404a40938316063c03687be803b0004001818d03161f4c0048019148e04cc09a818f0f7e1edc52b85330a4a06442968a5f087a1f6c2648429029603a43a880bb095e0074049806f00e2293c3e687d9039e0e2c03440bb8bc617f43f082df0c1d024e00c818d0fa6002400080030316291c09a84ad0aa629b200ec18b031a000c00087d3001200645238135095a04cc0c787bf0a4a06441978a1500fe01f41e980930c52281a00cc7d300320072049c18f03161efc19786790cfe2c54325817503a613cc3ef87e30b0e17fc478401d831e062c3df818d0f6e000c0008191012604cc3ea8113138a0074007806d0f8e29cc50c8a0901ed024e00080030012063c0c587bf031a1edc04981350fba04544e280010322062c19b800f00da29cc50c821500f9024e0c7818d0f6e0cf40c5833701f202e43ed80bb04be1f3a00cc0190036274200cc00100061f4c00488ed0a62207405b80b5069e1b4c36d90a10e5e19140cc82db0006063c0c587d301ee09ac07c800900020cf419b801900da097c4324019888e008c4da8231050e06440c58181137a024c03f86590cb6089c1d786b7064e04142398019002e275423383d913d6278c30d85bc80330d5c00c481d8002000c3e980090a62008c476833d031a0cdc41089ce901b077c0cc453191da0cf40c5818d0682063c4fc880d037614c40c6818b0fea23b419e8191066e01f440e806f144e208612f8257104123b619e8191031606341a0818f138e008c07b88ed0fea20340dd81a100fa27c440e48ed831e062c4e380f700460cf40c88341016a27bc45088650376068403e88ed13e301bc50e49ef867a0cdc12f47d38fa6000c00081910316063c07b8a0513de26e4006801f13e21e0c504c1a100f928163e9801b137127ce03c86ae8fa706440c5818f0ec21efc4f78a0513e61f4c3e681a10f8e00744dc4a0786021f8a502c0030316063c50249f9816e02d432149f3800206440c589f2817314cc29680b893df27bc4fc4a0584d603da4f9c1f700de01f44f849ef801e26e24f4c37306d2275214ac3a9006215b42fe839281430ffc050428d852a0a340d249e58cce1b64060802180420d3a4f0c3730ba60d3c4cd854893bb124c20942158416085416140e3851611cc08280e3012d276614782392135275e0098994939b11f423a835e939710a44e4c40f135343241a7499b8db21c5a4cbc037079a0e42481c903133616724c4c4770701261e11e887d12060d724c2c3d3072125fe23c85dc92eb09dc0d349718cd21b6a283c4e102c50c5e18b850702fd255614881a485270a4c16540a1847601dc05044f989f217fc3134953861a0c140984949862a237a497c8f70e7e24ae1ae83610ca713d432945018a022cc2484c4df02cd241e1b9834c920710142ce48fd8432069a47cc46701f523de01e839091e717242e784790bc123c6281862891bf140c85248dd87fe028a46dc29901ed235e1b4834e917700d410583b391760eca469c4a70841232e0ee82e303b123160fe82470345230e10681d88ca711dc32948b983da0ade15b81da8a57068c45c81dc80cb07bc3c980650a560b94094800902c522fe01e81311177068c45cc1d9060a0a3c45c412b841a22fc45d8309025607640d381a304e622e245dc20d117e217c0ee830f117522fe28285070b2122ee01c817e917308fc17182ca916f10cc1a748b5882222ae33486fe915306440c5889d841601f244dd0c90821225e16281329123004400b8bf290fb0ff42c3823d0b39217e10681a690bb11d442bc4fd0599210631085c68a47129c1c9409f814a027c11d852290730a4c2f048278b8625fa409c0af08c210723f5c29b0bc11e2626790f711661a7c308814d05620792075c0eb0c2108be1178594890f121c14e810e808f1fac02180470f111fae40980450ed919ee33d81028f8b121c2f047738f8a229405b88088e7708340ea4739805e076418381da8e23134c26c841e8dc7019c0308241014501360268a0682b301340ac44a3809a128a15fc04d057d194e02686528a73013486c4347809a4372166c04d0a710b2e026834684cf0b2c19482cc84cb099c19982648dc311341ab41e98b3a08f40f481d88d9f12241d783948a6b14d444646c5822a20e235fc5ad0822) (ReplayFast.packedGroup 6 0x1f820a7c191031604dc04981130efa08d4427818d045a17942b188830086158429a8605038e28443c98aed05562c3a05ac18b026e024c08987c1031a02d413f828b10da1f4c2e080c5020614d43e787bf01c21d1c3aa814f09d6221c2e1881c829f18742d7881c82070cdc29680e78c12185205ac191031604dc04981130efa0b4c3e08533030214dc19383f507022202049c18f0fae074c3e984730c660a5c07381910f36062c43a81370302024c4b3823507ee040c0b582ff05fa038c47a8345004627644584093831621d409b818d0a6e0d04049830105fe031447a85850b39024e0e987d30c660a5c04980e703221e6c0c0818d0a6e0d042ce80b50d5a053c3a988e50082282c034855f0a6a133c30940b5831e1f5c0e987d308e618cc04980e703221e6c0c58875026e06040c6822d0452239447a80b50ac6161429a8957018a133c30983f109e62ce214bc18f0fae0a2c3e9827f068a14cc41c4093831e1f5c299809304fe0a2c1a280b790721f4a049c52d031e1f5c2998093016602dc222895a812706443cd809311ca08b4073818f0fae04dc0c082970a2e1444239862d0fa603a44288326852f06443cd809311ca063c3eb85330a6e19741c0894e83a714cc19e85e08127039c0c8879b031e1f5c299833d066e02d429a84cf029e0c9411a89670bc2158c3e989570b4211cc021891f04d202cc049414f816a14d426781910f36062c43a85250a6e053c4b3856312ae0fc402181d30c961bac04a839f00d601bc038838311ea25642c383e083a706443cd80b50a6a053c4b3856312ae010c073818f0fae0cf419b867f0c8e1a6c0598263123d053e31881910f36063c3eb818b10ea04dc299833d03021f540a3c5e10fa502d607381910f36063c3eb85610ad6259c4ab8043099a051c33f814f016627bc05a891e828f06443cd83f7046a149429b864b0dd61c7c0e9839f0b2a01ac1da83830ade0f844ac40e7826e0c7c19082db028e0b5c0a182df11ca247c4b5856112ce21ac0c8879b07ee063c3eb853301ce11cc14b87d290d706443cd818f00361f5a066c23507ee0332427c18b031a213c08988888c3327b44f5861913c51f4e09b87d312d114d609b818b031a14d2414c341065e076c0eb803504451f4e0c5818d0fa50d1609b818b031a25044358115105104de0c5818d026e0d144fa879314ee21742aa8a7e9087062c0c7800301f11ea60188392868b14dc296803f068a0eb43d445cd8ba617323d4c8850c0e062c0c68137068a29fc5438533067a06444478a890bbe2a0c2b385d314f60e7447487a90082210a447c8850c12062c0c68137068a29fc310854d15090d16447818b031a04dc442891307260e3c01e8a770c120d14310854f15090d1619e8341065e237c1a24913910a23b62b28606911f062c0c68137111e29ca404c78100862022447c00f13891af635e8752910b062c0c68137111e29dc47688850426083450c801314e524062b48392910b062c0c68137150a152c54647ab8322062c44287ab00de2402476c18b031a04dc546888f14ee04c42a88a7e911f062c0c681370aa62a32445c3d3072921ee11a859490cb11cc49d485d80620ea41c9485580da2862429c02313891f7e10681a2838f071c2f785e9111d071e0e388748d9b43dc30846418ce619843ef416f89e61902081c16f07ee08d43668327028a19c4081416f846a05ba3eac23508e60a2c16f885302df05bc0b68327044e19c43ea485385be133c1fb823508e60a2c366851b02d619840e981410bb521460c58875031a0c0417e80c50b8225021fac671044e11c41fa48378c3a16bc2ef48218316063417a82fb10da1704062481d8a660cf42ef45c18a660cf42e085de8fc7149419787e18c0e18a21fac02507ea1f7e083814101311f760c5818d0232045c2f788048fb3062c0c68879022a20da362c18b031a1b123dec19103161ddc1fb83eb10ee160c43847b5831606340c787b5022a1ef23eac1d30282040a150c191030206340c7883310a621443b887bb109e0a841548631051608d41fb86ad0e4a16523e9c8510226222a3e7c113099e22323e0c18b031a063c3e081130f750d2e319828b08e60d2c2ec47c984fe1f1e48981768f7f062c0c685f30bd214d23dbc18b031a179c362c6c510f51e96226893e8f472734166479f86ba0d843cbc363088e27223b6c76d1be210ac792476d885210b46f3476183c60652380c67915151b0610581a28d0f135c0b24297852e1782120c241014919f610981dc8cf709e447e467986be0fec1b0461b87260fe41ca460f86e606d43a085470b8b1c1c34745bd822e093a2d2c003000243aa107c429119907fe10781ff0595048e001812300cd14fe12b837f83320dfc127453187f21c44210885d083d145621584108a1710dc229841a8993078c861819908df1994348443580060182164c42b12bd097e3c380250f91085619e818b065e063c07b853f01f105d6310858a82e714b429b85250a6628ac01f8381137a0dcc00c414b885226a43cf41278322062c03f40eb8322062c05dc3cd00fd02e685e824e803b062c0c780af024d00662998191031a14b40c787d3001200643b68761003a02dc22287a0803b06440c580190ef2063c3b0818d0eda1f4c004800300020cbc4e08855003a02e43d084c908de03dc05d814b02ea)))) (q (q (ReplayFast.packedGroup 6 0x146c1f883f70fee158c40040e78316063407340b7810604dc0298071022e062c0c7818d02321ecc14581910ece18cc0c080cd0bca02dc073c4c1097e20142b587f6816f04dc0c6818b00a601c408c8181010618cc08b81910ece063c3d9828b019a179405b856710090336168822d0d5902de041813700a601c408b818b031e063408c87b3051611cc0c887670c66060416a86110d5a1d4411a822d0e1a20042f283f10ac61fda05ac083026e014c03881170316063c0c681190f660a2c23981910ece18cc0c085f309ce0bec05a880509820b5430887510ea61c3435683f107ee08b43fb88010ac6179205ac07105f6014c27385f3010604dc08b818b031e063408c87b3051606443b386330a66060429b80b5097e1fdc2af856b1002179411a82d1019a1ab429d875d0fea187c30e85770b620ddc3fc83590ff902d609b805300e2045c08c809909ce020c0c5818f031a1ecc14584730c66060428d86730316063c0c687b303221d9c00d8104813306340c8818b0ece0fc41fb87f70abe2002049c23507ee02da038c053026e024c08a87b501ce04dc0298071012604540c684bd106206443b58099106a020c3da806d0169039e0c6819100361daa05ac191031a1dac1fb8235051611cc299852d012e196c35b9101020d01c60c8818d00a604dc04981150ed6026441a83f7046a13a404187b5051611cc31981810a36198400d8071012d02660c68053026e024c08a8099016a202a04cc13700a604540818191031a1dac27480830f6a0a2c23986330a4a062c0c0832f01ce0fc41f5882d105e157c36281c70bc6179c04c41c7822a06340c8876b03021ed4274810301ce0fc4416855f0d8a158c4088023029f18440a3c74d0d6e0412081c18d098212fc362855f1059039e0118231016f01c428d8661012d024e041813700a61ed414584730a6606440c5818d0a5a1ddc3f984c3016a21640118093016e0fc41fb886f10ee158c2f282db00820a14336910110e5024e0c580b510b206443bb808300a604dc292832f01260fc41fb87bd10de21dc314855f0c0d024e3da818b03221ddc0118231031a1fcc261828b08e618cc0c086410e4a146c272887101c6024c43b40e38a7a201a05bc13700a6062c0c680c5016e139c3f984c301061ed4239863303020cdc296870d0ea2038407386c4816f0cdc29685e30c2a1eda05ac33d0682070a049c5370682160c2ce4083826e014c0418117031604540e988788107014c09b8533067a17840c5818d0fb204644014053826e06440c6809310661dc4029822d046a205c2ae884e80e305b4894810480df11cc14589c280a706340c880930ee2062c3ff806d031a024c0c787bb03221dc400d818d0322024c3b880b7012e089c0c787bb00a6038c3e9405380a60634049883303161ffc17c818100de01c419382d10ace205a038c18d012620cc09b86350ab2213a037c18f031a024c3dd827f105617040814053816e06340498833026e062c3ff82f903221dc40a78509010602d4062806f028e025c32c80710eaa014a0a3c18f031a1eec0c8801b0ee101c60c68093106614d416a863103161ffc17c818f0f7614cc19e8181044e0c9c14585df0fa501be05a86050316063409b80c5029e020c04987ff03221dc41a0832f00d601bc40f814700e208843c98a11010e1862038c093031a062c3ff81910ee201c4422806f103e04dc05a80c5029e020c05b88330ade161c0b781fb109d051e0c6809303161ffc09b80b5018a053c0418509106614d416a863105f2063c3dd8533067a06042d7861d0eba1ab41458146816b06340c580930ffe06443b880b5108a071c037881f0b121f8a0e3c093031a14d40a7818b0a1220cc16a86310ffe0be40c787bb03021f2441585c10fa60a2c3e340b5831a024c29a814f098e211c0c58137099618e4284883305aa18c405b87ff05f2063c3dd81910ee2060403887c9105617043e9828b0812192c3798097012a009401f883f0fce0de41c183530775020e29a818b031a024c3ff81910ee220cc09b8525065e178c15885e90c1a02d406288450c5201c451f8ae70426020a0a7c18d012620cc29a82d50c6202dc0c587ff05f2063c3dd81910ee204dc0c0814f0bd2031405a884500e213c43e48865105617043e940b58bc61494197818b031a04dc29a8093106617a406286290ade14cc19e80b50bc20a820a7c18d012620cc16a863103161ffc17c818f0f7604dc299833d030218443a387530eaa1ab413f828b10561f4c2e080c509e620da05bc18d012620cc0c587ff05f2063c3dd81910ee204dc29981810a32144c1f883f707d618e442788450ac6157c29a8811016a18443a986ad04fe0a2c05b882a816b04dc292818b031a0cbc2f185e9013303142c18628812704dc0c580930f82044c0a781c7016a0c6c15488210fa611cc04c85350f9e03843a686b7020a04dc0498113031606443be87c1029e071c05a82f710c60bd4114886c813304dc04987c10226053c0e380b50316063417b886305ea21b415381910efa0b4c2ac884f01320a5e2b385e481330fdc02081e50d46089c04c82298046276442d41c78322062c09b809302261df40c686350c62213c446855f0ac2220c0348043136d053e0c8818b026e024c089877d0a4a0634197822d045208d42f28863109e15840a7816b8b0a) (q (ReplayFast.packedGroup 6 0x108c27584f90526146c2858423086615542634293805e079c3c981d5053e08442898467052628fc2954293805e079c211843307d60a4c2a88db721f2345a27cc4231ab210cc27c42f78a2e0bdc29a851b0a32119c2a885551ae2158646788411072120c1af45358f26075414f85350a2608440fb8561035a119c27386d30d2e067c135831f863e0d822b0c02f03ce36bc51c845d052615446df45139b3a36640d685131ae914d66ca85199b5236946d181ad08ba14d217bc5171aa2353c6a9845d0a32288401781e703aa084414982f68a2f145c2148d590a77003c5d245178a2e12dc28d853b08ce157c0d6835f06c60d3c36987070aa215542a48d710ba221022afc5551ad114ee6d48da5035a119c29ac35f06c6190c12c8d768a3736542aa8d628a3315546a44517805e1e4c0ea821109d20a7c01781e70a2e146428d8a3f08ce14ae14985511b8d146e14f802f03ce119c27386db0dae1ac437d90b70822289c24782931b05146601781e71b3a28bc28c8447052615446d04519853e103c37f86b1216e35d228bcda91aa236940d68d770a2709640cb8511a172143635390b6897334ec69c8d43097234f4286845d143a00bc0f381d504220a4c2a88d46852700bc46781eb0526210225cc429097214362aa8d32897334e425c84110dea1b44340834e898f359c2638d028a17204c6d945098672343227ccd4f1aa6131c68044eb884636546d48da30866117487c8d0a89d30ce415844e7957e0d3a221c3630c8606ac5ce44418886149c22044c788ba43e225cc489091e12446a38d190c420b04304434b86f20adc1a58017097112f612c8196897334c46a984b71a96096425e8d5506d20bfc1a786210dae42d438484b8897b10cc68080ab08d912e62d685ab0c16174430185c9053e09ac125434b8696005c25bcd490aaa3542246c5510aaa35c21a5c379069610a41f88793053e0b0400b84799aa2352c68d8259081312444af43f1802e34c21bcc0171ab10d2e00b82ff9aa20bde2a88d5c856f0adc1bc812905ee0aa41a58d9682530bfc0944379856e0de400b83f087eb06b41b4864287e335246a982a90aa635721bcc01706f10fae0c7818d01b628521ddc44704d617442e543b1884610cc87c8cfe86f30adc6a982a902510d6687f8d00856f0adc1dd885d091212b417f8359076200c41bc84110dea1bfc36886b106a20e5c1c883cb1b3a358c69183e1855642da1ddc2b702520bda1d8c429069636721bcc34b1ae904a601881e702510d6669c834b879625e215bc2b70696005c6a48d311ab2352c214825910ba1224256895f0556346a1a5c2b70062005c6a48d311ab2352c6ae842904b20ab4127895f0d5e122436c8345a1a20e4a15bc017056d0bfe3c981f903aa07bc2c3829482530ea43c981d510ba07bc17f82fd060e04a4163431f8b12173a15bc03103ce34c46ac8d4b0852096418f825908522e4c1b5834f0db61b5c35886fb0e1242dc20885ef0b5907ae0f582b6864f0abc249889e864b0e9c16643218966011218fcd5d0c420c7c46785c9088e174420786950b550c7e510826b12a61c840ef82b704ea0b2a18ec2af0926257a18dca351b2e0c661e5835d06c20e443298394861734342198db285ff0cd417182e505fb00c41c888dd00d10bee23d835a85ef0bdc2a982db1b410bde6b182db879607e216bc391072a0e5c24490cc856310a42158d128553129c42e42a189120a82153c3cb0f3d0a861cb8392853b030c40c813f03be019a0f3c1e704020762037c18700dd0a5e169878882b300b40ac40d18c660342142c18706950196017806484db14ac0d342358c66176a04ac2350129048e0028122813f090404f41c1917e069a0dfc1c1067606fa118c01513ad02ee01b80ba8453029c2854227815e2602110c8bb11f907ee01a88a88257062c09541d3806a2272070c4cf01c1071e01a867c81d700dc07541a189061faa0c0c29d0f8905ae23c8826826f00e42eb4119861613e2083c4851619016626e805882070e5c1c840e786e60d3a071c03d072503360628d451a86232467f40c5832e096412b8d12816f13141cf409587ee0254136887a816b12e428e84b6813309e40d3408389aa1852038c2370435014e6cc8db907623692022c52503160634197813700a601c408b8119016a031405b80990a12143427287f9008a201416a86110e9e1c7c3f0818d0322062c3b3856f0b0621ec40040458316063409b805300e2046408b80b70132123428685090106063c3d9828b03221d9c31981810aca1fdc2b385e500d20114501839f037a1bbc4fe82a7019902de19b852d0bc618543ee40998316063409b80b5018a020c0298071022e063c08c87b308e606443b386330a4a060419780b706320bdc3f680e70132201430887510e1a0fdc0b588008133020c319813700a601c408b81190316063c0c687b308e602dc18c82f50fe20bdc3f680e702061a94153831d03221d9c0c080990d921c7c07187f7052e01140f240e38132062c0c6855f0ad6038c40040e78316063408340e3831a06440c5876706820cbc07185950fd215bc0d08829043902de0c5818d026e020c0298071022e063c08c87b308e618cc05b80e70bca0b440818107898212fc40285650fed040e3a9818b0302063428d861101322012073c18d0322062c3b3818101ce) (ReplayFast.packedGroup 6 0x36c439d8d66867300c419c8d971b663434220825d069636ba0dcc083047606e42d781711b52029c23685551ad916be0b885f302e2029c23685e7069e1b6c358861904b216bc32146199aee15546af4171801205c2309c3690c1b226c1a741b9810608ec0dc8d9d1a2636ec1b48d7f0bdf0d3c12b86db0c861ac42d741b9810608ec0dc85ef0be736542a685551b361cec6b145ef8bae179c1a786430db61b5c0d486b10df606941358279049a34143d28d808bcf0dac1b48ba083731104041823b0752217424481b91a12366412e85150dea179685c86d10d96065c1a785410b5506e60cd85d7124617944af84110d7e17b416a86f50996184485c86d10d961d340cb8199069e16ac34c822b06d60da40dc45e59a0a35ec28a83691351175e12c825d1a09172624882ab12bd170634986af0b73065c2d7c1a914d609322d0c6f50dfe42e428bc6b10a7d08ee11d84e99a7612e62aa8d330e760fae2a68d40863f119c18f434b86d20dec490423b847608f650e8031063235042a7854b1a66351c0f7879303aa07f44818294847725345c840cd84f2188446781a50b92115c3f54083819a020c11d823d07d60d2a204c017063508f611d823d081215346d444098852168211dc40907d608ec2d780310866003c28b440980620d661ac84e91b650d6621484330a11052e11e854f0a960d642148d6d0296371a1accd67029636da11ecdc1085236c211dc0311ab210a421983591aa5020e0668409010617942e0823b0a9a153c6d48d650f2612e414f85b91aed08ee06680830bca355c6d38dc10aaa35ac0f781d50e72088c6be8db9047a08e411d8259035a229c04a87808b830334041834b8bae17041a545d78bae355a2f2cd410a9a34ea041c409019a00c40a885e50bce153c2a583a903f2148c1df80831ae1179e01883a903f2148c1df8dc30106154c6b545e58552175c2a580171b41140e28183e28b5f005c6ce451b802e34e2204c0cd0a3616bc2d884091b6216862a68da288131794204854d0a9e36a46b285a1005e369436d8339035a19140628d768b430d3c1b1890b09ce36ac22385a08813369c6e085510aaa370c6b5802f0f260ce414f82c11a2234ac6be825d081117962e085d68bbf09646ce45d7802e366a2e0c54d002e36522d8c00f172116be066851b0b5e17042d88db08b83164c28d85d70bbe153c2e045df8062153c0fc885d077e12240418d69067206b43a48d030bb71a4c0e845d78062370419c8d1104ba21746dc8489035a1d242e1c693032d16c62a785b11acd17066b685b183f20efc041c85d075200c43c981ef03aa07a439c82230ada0a5419a80828b5f005c6cd854f0a96358c0a58da0868b12241a245939a82153c2a58d330296351a28dcd5702a20d2e2a68d508527134426c839282a3355c2a7854b1a9235740a5c79303de075415e8295047a088a066c14b019a0a4c27c815106360d2c1f5c423015e260a1a5c53b0852056e0078b9e82a30fac2118d591a9e10a42198d531a02002405590f901be107c22c844f02a2056c16684b5078a0eac2cc858f0b160c5408c85f90f2601c42b640cd85260d2c0a584f90a3603342c3c45f0ac702bc2afc41d139a1c021dcca391b7e4394057845f044e0f1420e89cd094503362b184470b26161c1dc8da906be36ec2aa8363035a35b41a7802f0db61b5c19c86450e1203346bf43b9888e0ee46d781ad06be0d8c6bc844384b2190a1dcc447077200bc1af8363069e1b4c38385b10abe36921dcc4430aa2155419c835f06c60d3c36986d70e0e1bec2d88dbf1ad20ee42d745b1835a28322d7cd0f1a521656248851488870ce41af8d0b04ba110a2c3c4471ab20d7c1b1834f0dae1c242c388cd1aa9164e2b184471b6a36ac2a885551b9235bc3c984e705821b5c69786fb06f9158e2b185950b2636cc6d485510aaa371c6b68793053e0b046968d7f092209bc44f45938b5e00b401785931b46169e2aa8d668b2716842aa8d1d1ad2124438281ad0ba61d2437a86930e2e1cac36885928b4336940d685d3081e1bdc37a870721721b4436585938a8a06541a885a70b26077c2d045af8b5e36bc0d689e1173d16be19c840f0dea1b2c0078b8d04ba23345d045a1872e182c2b645959ab2354c20786f50d963554107858784b2352a2b1cdc51b56356c6da85631a2a029c23685551add158e20786f5217207440d68dbc8a37353c6ce85631b3d052e27c80310296146c1e58395072224ac1f5c423147e10cc1f5451b8062367421484331b2e43fc684414b89f20d2c149851b0296111c18d857787960d8229ac25913650c6e0078b9a8297146c0a5831b0a6a0b6c6ce45358ac614ae1e590e486370b6c6cf414b806214d418d8031029614ac6ce414b8062052c2b1cb9b035627846cc414b87960e541ae848906c6052a29acd9f1b6a14ae1e58395072212241cb90cb0819146e0188a210632353a28cc00901b9145e05790fd1719144e01883c107460e42285c453083913e600b83b089d71b3c20644c7836a2e4a1d8c01117250d2e1498d311a8a350c1f88d39069610a469e845f07610d2e69c82db1a760d2c69e85551a661e4c14f8d3521821abc36c84b988be139a1a5c5510aaa351c6998793053e0b0468c8d350922257486042f792560e5215bc4a70a4614c41ca4293856e0d2c25c851705ee))) (q (q (ReplayFast.packedGroup 6 0x5462d88d3082970b6c0a582db04a6164c0a884790c86065c1b186930dfa0d7c42e8489088e103431c4479835a06ac5d043118696260a0b8c03106220b341df8390821336a42148da281470f24188408380a6020c0b8834b0146108c20e826500120a3408482eb84c20bac06c43f186e60fc221cc48d1b5a154c6b243f1836a190a02fc18d0322017a17ec3a9066a0bac0f982fc86f343f4132430b88ea11120b8c0a303720de40b88da3014e0c2a1bcc42902e2196a051c379014617ca090c2e104c1028e1bc826509d20024053910f08da179c0908619069e028c36d855505561ac485b8da886f305c41324325851a0982041c05301060d2c1f8837909f20c946ca855508da358a1bcc34b00620de487e832486f30d2c1bc8433002e00c487e8d0087e3014c12983f11a72353c6cc81ad0d36190a1f8c05304a60fc400b8d5506d2131c321434b81560992041c083069610e400b8d52887310a41bc408380a6094c04184391a72353c6cb8d951b3206b488981970d261bf41c384108873020c12983f10872354c1fa8dae8873005c6ac82a9896e0bfc0f78793026e0a7c23c408384a6217424480830552354c6d783f51b2d0aa612982a91a9e36640d6868d032d0aa62f3860c812b0dac32140838a3634c2029c08300a6108c04a82a9087202ac87c81090a310f161e285990b1617e42b64439812a0aa40b8865b012a0aa40b884291b460ac4185c46d0b4d0ac60b880050cb602cc2148508855306e418582a8812b108c21c82b10a32025408490f8812b02541a5865b085212ee0088b9e812b10e404a82b08873029c18543a3885235b21a5cd9d0852365a158c2b1064b36742198d0883cf00141a5820d03ce069c0ee830505950c461d1832485630044158430b815e06e2158cb8d08662e920dcc2b10615014e0dc80530872014c0dc80af05530c4415444b98e4a056224ec3050e85113e172816285e717f417943e38ada019c17385068623113c4e6841c85e70b9c30a42a9815e117c33e40538372020c02980090156245c887846d006213a430c85f30242028c2aa82ab1b52369485b836913e5028e6b28d6d1ad2028c2a8825906d235c41a780cd0dae1a546b74109821203b40d281a7047708e40e14225836a27820f8c2ab049d048669285551a39028e2a685551ad50256004894a80cb0e5430d885680a706e404182a90bae02bc04a80530842107433e84d10e4a1ce4299848107c603e407d81f904d609dc139817f1462048409787930b3601940f882f3059501962b3861500d20cd40514053815e175c229806500a61c94222871109ba136c0f8859d0ada077c0f781990d321a4c36c834f06d236942a68db880a7089449486a300a501961d481f910ba1264032841506f61a8c34c823b124102560dc80af01060254210841d0cfa1c9439c848101f203ec13c827702fe28c425481210c4e0f742c8858b04661b2204ac08303721cec05782a90bae1184229845b0a26025420a8725088a0f74296871109ba136c1028311005a04ec051829f00d2077c362819886230c44102873b02fe0eac16581f305e615b414f82670e1a16140d381a304d606a40cb8691216a092c30c43ab84e6236c0d240958e76107c04a83110756224c24e8627097216642c543ab883e02540bf886907560464133858b0936166425c43ab883e025449484f1123a0be40bb86850d1243dc45986f3075612ec26a84d7126a208c16a811302990eae48e8929083e15bc33684b90bc61afc1f383ab0bf20ef4491893507360b54308451390ba1264289841509711d4646882c30e870c1c0d341f183e201a4124856c8623085c0d383110b211ce628e851f08891c96294852f08891c7e310860085e707cc179470d8b16156430046cf8db60d3a364c55b0aba01a2362c691216a093c30c46bf8b161564301459b872e0d4436d87430c3108162cd82050b1d025627b80948d470dec49083690d370dcc5cd40958ade0f742cc83ff126202543ca44b986ee0b3449089e914710aa66a18d3919fe34fc69a836904b60d3c36d86d70d621c2412785ad097217b469d82a91a8d1a666b1854f1b351a5638488cc8cfb107433e84208cff00440824679878a16642c74539831e14e221cc00908be10e229cc18d01ad10e605590f906c219e42108439139a13dc29c82cd031e035a2ebc5d71a26095c6bf40c5832e03142eb8d7e8cfb134422241eb805e07aa339c197067f0cfc348434785e20d1c301413f827e019a336c4b50a3e13d43d8434b841a232a11dc36b1741019627b873b00ca0ffc1f141b9810606e411d834a8cc30a7c15587931acd0d2e1a58639946a00c418c81f91b620efc2a7854b1ace18e46db465d83be0a7c0de423b8476187e30f865b9b5219662a685551b821cec6b6461f947e00c416d885d1b82153c2a58d6d1b8e09b40f787930bfa18d211dc23b0c3e1904323c2590c521b6c2dcc6450d6216e2320cd770c32153439d8d7c8c3f00c416d83a903f221741df848908221bd430f82591afa153c2a58d5f1b0618e60f7879303d20a5231ac2db0752261c2b6462d841a09b22d7c5af082118a61a8834f072e0d8c1af835d088e187c37a840e8c3f42e43658197033216b40d481df0c16068c30ec87d0ad916be6bb84911a3d0ce612c85b88373020c11d81b906720d2e6d1854d0aaa) (ReplayFast.packedGroup 6 0xaac0568edf146e23f4696410382060964390819904d61a4485a824f055613e43448e2d1bee23f46834103800a38bc7298d13091a16041e98102853b02b46e6414f80c6130437e86d90cce01742a98441092e0aac008829d04b242dc35390b90d9606640cb81e1098610b420780c1018616b42248287028a053a261cc750d1231e214ecc7d19ee0a7466a449784ca01741c180050a12095c2d8842d081e030c208844b0986122424b83930e0615943a380e1126916c60568c868a1302b463744c1814e1abc34980170982078c3b08509033206a4155825904ae094413581a51c05130600b86af00ba1304155824f216e095c63e45098d26078c0cc825904ae1422260c05d015a31bc2cd8c7e80c7029c00b805d0cb616c403184c104ae005437e86670d0a10b43d282650882430c06184111976326c6308cb1022a0264084807b10d11a1612b8cb9218610ac7e2429d86d20a72260c6fd0db23824709842922410d561aa840e84fb096412b8e1280c7005c39586af0d26017434282570b3617fc0cc824f049a3d345588ab5193609f4168822b055e0a9421581411eb221fc2d6806321ee130430846859be6170412c8e128b63196c02e868504b218541328441082e199c36c86fd0e5a16c4344868d085a1e9406184110b56103c86181150ba2111c66b886901de172a346c015002e1982344c42911ad16c600a80170b611a1600280150ace0d141d345679a2612642b345b1800a1a0c1a285b08d0737fc24c8d0e8cdb06a43ef46619a0e12646fb45b18b62362a32dc0a70cb6198433680ad1d1119f62cd8f4c8cdb095c1c180050a2e164c2d0872d0cce02b475a842d0b5a104420780c30bd6133c070844b0e8e1c0c24b466184ae00142158345015a3a3c1b483f5069e39c436c859a8cb7196c0568dd28cb702b427c8ddf0cb6373a03cc0790c29196e214861506d201e21a2c42b0a2e168436d83450a2919662148e128c83001437e85a10b363d5231cc0151a4118a610680988c4f047c33b86ae8c3f02bc7df461984b607c214ac0a71c19048e0088bea80cf0ea40fc885d03de1e4c0ea812309ee21f4033829509650f8e0018005075207e40f7879303aa21f41f1461584b20d62309c4ad072917fe12b81968be702bc79e45e7815e407a1acc6930d5e0d6226bc257082d0e9e00b8d8f09323de2033c003000a0e9c3d484d700cd145e32285168b670aac3414499800a12622d8cb2107663dd22d7c08509f612ca2c8c3d3038e084c1ca85ff0b21169e0088c028b37095c2e045938d5e1a4c29f41e783ce08342c2c1a7051e068a2bdc245010503361e98d591b8a03346e34567802e380a02ec353002a0172291c0a71bc9146e0568dd08a27029c0568dca8a1b3a4c29f8ea48a1302b46ef4507815a397227cc0a7015a376a274c0ad1d4501761d4805c89cf029c70f44c7814e37d224cc1fb0767082c1d98904891b029c72a44178c8a1ac41ac416388520322041c1a3034e09cc0e1405d82c6020c20b801100ba02ac614405d800a0e441e9805d00ee30b400281d50931105e008837b014e1234002839107a61ea402e826500ee075420b84998a96153c60985231811105e6278c59183e31545dd841704b20da42198920891b00440578be0839702bc81041638106072c4b08011185e029c0b18bb08773029c6f741cb8f5212240e5860d085610a424641cb8f5212241dc849906d60da4053840b0f521224002839100ba099422080771772095c21581630a2a16844af88ef0396303a24cc49908de183224cc36b06d23072246c01108f3029c5de446f885610a4206c0a71c450ee61dc84110dea1b441a7836b06d22f8a1dcc0a70ed90e8e1b981b5220d020e1d1803f010636121d1c03f01060dfe0088b9886f309e40d24359800a0dfa092c6dd06ad018e215851504ae22ac061405d80060014092806300c20bb402e434b8856184a192c46f0181049600180050f52049403042fd8e7a0742158c36b116d0a76215834e847b147429483da83e725c41a841b983521cc20b1c42d0f52122420886f50cc642e4001800504ba0a720a5c429085638ea090c3d31bdd042621580c9800a0b5a02ec16300ba135c3d4405380a6020c0a580c90696117c2af40c985fa048406481090b4e10a432c40c9819200b417e823d051a094c1928335037236cc6d78d271af21794330850c83731b1c135864103721a9c12641b98da218a430f40c986f208f406482b10371032600182fd04a6099419284ed019207cc033839706a2444c36d86d703521ac437d81a504d609342d78d7882430a3409042fd851a00c41ac82fd0b650d6642e83a90062000c3c7832503e6019a11ec23d09d10486090879286231b6437e82a993260d3a0b9c005064a0ba417081da8297020c029814b069622640298083029605cc1298151062211e43218197081a1a4c34886d90e120aa41b98ba5119a139c22e8ba6855315342a883b91b7105ce01883a903f20aa41df818d147205cc371431184a628846ac8d55055217946a886a70aaa35243c9829f049e352a154c1f910ba126418883c902e210dc132414b80a6020c0a582a9021215541ac802f0746359a154c0530106052c0a882a904a611e43219113032e1a4c36c86fd081a0e1c24683730af62e7a246c4111b5d10366d2837317390aa66ac82a91aa5)) (q (ReplayFast.packedGroup 6 0x29c141414780ba051c12b842b02c60da41a786db050b191435881990392093a0b1c05d0aaa01240088c42828f01740248163050a10a412c85e50d4e42dc2aa82ab028d0a162aa865482c7196421482590c96172427c4147814e1922084c0a7015e37b202ec16300ba051c14281090896125e0578f3e88970da4219825b069e1b6c36b86690d621c2406180c1049a093c46685ad0aa2038417a827f06cb1d1c359801704e10426057810902c6095c142836900ba3fa4158843307e90426142836900ba058c03c8017015e042216fc0af08950ac67f48f53086617ba142c05d0be6051c02e8163050a183421982570c2a135c33386d90e5a030c06082b1069e16b42d583670516041433590f70aa20382142c0af2121051e02e80490696051c1b4805d02c6012412b82851fbe10cc1a783f50db2166c7a8428586d20a1403cc43300f10a16024848a828f058c024907f1fb63ccc26b86db0562310a02ec16308560b7c02e8369069e1b6c36b86690c8a1ac437d87090a2a103c2a8849108920044142825b0186030412689bb01c209fc0a34285800a02b42868e6a80bb0b7c0b1805d050a3c040568e8f09d6005c3204285850a125a02ec163085600147a2805d1fe10d5637e85c080bb16841aa805c85bf058c2158049000a0d941b4834f0db61b5c33486b10df61c2428a84bf04b6030c126824f13760b7c17a85f5022e038435e82b2897f3f7c02e8f3686cb058c024907f1fb63ccc142c25b0856001426b85a100ba164c36d872d0f4a145420783650cce0d442d584e3097e0a140604163814e142400a8017015e058a284c5090ace029c34180ad1c26373c34490c909d51a0e024865b814e382a2b3c509014e383a284c65b0ace1a2436c8615002e005405385088acf029c00a85668cb7029c00a80170d0519660538e528cab029c721464b814e3902324c0ad1bad18360578fe489d710a41be41f383e6430a264c0a71bd5122e057907687ef02bc7ec434b815e3cc2141c0af1c7d0956057825480bb10ac28b86ce809302bc008805d00922f820a7c015002e0a0a084c01502110176057804900ba25f2031c0a71c390176057834b04b2018c024805d029e078c0cc8691216a42dc15580ad1d5d01761a5825900c6012402e83f703c61c740cc80110d261a4433386d9216a1c2485b82ab055a095421980c301820d3c2d6827f06ce051c07043f784b208b421980ad19060aac85b86a70bca33aa1a5c0af0092408c0318049069602bc0f183f703321a4485a824f0556112e0568ed087ef095c0538e4c869702bc02e804919dd053e024805d199d018e057804900c6053c7d741b7815a3a7a0a7c015002e3d9424c8d7880c706dc024834b04b2018c05380ad1c1a3a3400b8f530b36199c86184331f7d018e1a58259036e012430a8667014e018c00a8017029e430c21982828697012400a801702110a0e7b984991b11095605380ad1bb1018e0248015002e02b4031422d815e029c63b41b7815e01740248cb5002a31a424c80171949064e85c85fe82c738340a7cd0d093237f2084cdb31f3212647f440639a4e126473d40498816018c0248f0902120124205806300ba32f405380ad1c2e3a64803825d085a1322090c6210c1104262058063009202fa066c015002e053a05fcfa9002a005c6b984991ebd025e0d687608093029c05f840b00c611bc04b8049000a04241d7812106d20d2c1a7801709121b4c36d801507264284322854f0dc2154c06680c70aca3c6478b871f1e2503360669028824311bc81380ad1d423c4408dc25d099102fe205804900c6387c20683690d12058c36983af2142005c2a780150dc2131c7108d050cf6389204bc05d0816018c0248cc702c6153c00a8cc507a6318a025cfb51afe12647b5404980c6001408d81210856024c1b4834f0da61b5436d86d721421c1c32a86690df6005400b801104aa11240a78141218602fc28a8283091204141c9866f072e192c324804b009208b404b83f70a8e064c0db414f815a053a12ac00509d60d5a0a7ce731d0e126468f4093802a005c7d880931af5048600a80171c0e341424c8df48237018c02e8015002e3274657849918c5024e24c8f6680c7024c0a7865900c6029c6f38f250eda096c0568e5f0556430c12786630d4d024e0538659029e018c02e8005015a11043b680c9002a0ebc008865b06d20d3c30686d30daa1b6c24490a10caa19d4334854f07260d5c1cb83a50aca156c224844b02c2048434282ab0282122c8618049023602fc425884904aa062431880928d0b34641e98e688243048467f465b9a7e0f4c2a78f428cb3018c0a7805d191e017432c80a718e1196602e8109002a317c1e9854f192d16c612d84c38282208a0afc15f05ca0bb40ed414f829e018c77c801700c6005426145099bc2126467f44c39dd2126469b414f814e053a260c42b0cb1053e0a78063000a13041b4876d069e1b6c30686690d62005400b8489072615a42618de31e0a02b412d90c31cb5130e00284c303b60a7c127825b1a86126477944c39bc2126400a8cfe89833c0424bc015002e34fc24c8eee829f018c02e8015002e322c62f84991911040e244839280c7029c03184c1029e005c2a7801503c61bf436c800504ca110408182570e4e06641358691216a093c24b842d0822238c2448900892f) (ReplayFast.packedGroup 6 0x32415583e3054a10ac39c85f50f3e19a4358872b049e095c1a583cb0a9e3d1a1f1c43304b6093c35786a70cce1b644f286cb21860304061834f06a216ac0a2847107da19ba152c0c90556122c24b8257049e1a9c85c819903c602bc67782db0a9e424a064c0c908561ce433486450d6200841f18f051fe2095c29e85ff017a430c0618199049e06b40d981b1028607941528ab50c990f8e01085f50e561ce4358866909ae0f8c1a540218bea1cac39c86b10cd210ac12d89bb0b560c7406080c3049e0a2c239811701c214543a686f50d6e1b44010810487c710ac3cf83cb077e02cc20580cd0d1a1ce426b8111000a07a41f18f471552350c64c815f002605047798849020e09b42b880fd129221321a5c42b1e6e3ccc12d89bb0b560c7406080c3049e0a2c239811701c214543a686f50d6e1b44073810481930d2c064868d015e10666b383f7801a3022078c0af1fd103261a580b307ee10cc12d84c30be6032430a807904ca1b6c396866706c610641a885ab017a430c06080c306be03341f684cd073e18cc239871f01e21ba4434816d0ca1130e12d843301660444002837107c609940af80af019a130c64943f7869602cc24b825707ee004c13280af000a044405983e302be2d647cc86c9125e09b4083814101421da403687ee87ef02bc363434b89c6122c1fb834b06e3096c21984d70c2a01e436d872d0cce0dbc1b8837306a216ac86180c101861334337c28b020a0e7c375866e8693001437f86db08220d24207476b8006001448b8df28ecf000c00289171bc51d760578f528eb302bc77f4479801a11e23aac0af000600143aa40fd84f2119c07e890a8eab245c72546c5815e029c362475387b2084c1f280f111d51d0e0068be4820f1a34002818b125e09b41e48b3081fb069408380fc88330d441a7839706c6106407147398856192239ac00515523bcc3168f468e4f0d7c0d085ca883310641af40938126390a392c25d086607ca38fc68d00a631a20f9c39d03e51c4e342849917d91c46682868d1c351c0e6bb8f6315f20eca379c6450d620ce2371c43321851b862198e0c87af06d42ff413f872e04fa1e3c3d7078e0b3236ec0050a9a15547f48f9916b218b484946d5800a2a0c18c8ed68d9f12b442e46c9a0ee3fa40338cee8d8f41dc3468db28d8b38fc3468d0c8d7f0e741a8462789aa12c22cdc62704a114f62fa859a88c7118c1ea836085ef12b41c9410388521924064c259082d0316346859501920f2c35f872b0d26102c00280cd04ca175c06285ab05ee179429e86f5126210442ad810285ef1a3417b8d69018e014c63546bf9ada153c6e046bd84ba430a359c18f066e063419e826101b51a8e2d5853d12611a66796834520211a5612c86628d1b00143304093800a299c0498d1285ef001453182f68693111c244835f07260d8c1cb834882e3001455c80931a95028e05184a5093e05c2342c05318c515ee1f283d9043223f4398857b0eb11a0e37e87348cff0aac7e540a3872a028c1c9467d95aa1042331c5950b81198607580928cb30f34075892e8c931bfc36d82a88beb10ac1884595800a1b6437e82a186a20a8420840f5800a0f9410c88fd07b203d221ec71302dd0fd600282930f450bde0498d0e819b001414989cd0879024e4cb83cd05ed01760538e16809301740498049017f02bc7874049812601740248f0d0a0e148c78a8f091e2202fc34440938126017402486490c96179c06681cb815e4002066c06304ba10cc1b483f5069e1b5c00a8709119a15340e580af1eca35e433d9024817f1b5c37d85948127017402480931ffe155405f409380ba01242fa842b0cb2024c1b4834f0dae1bec2ca85550199024e02e855501251966215901520320da4344825d0dae0fd432186fb1ec606a43d281a504f2406a2fac05d009217d420684e70d121b5c37d84eb0a37029c28d4655885a1042325c0af2045192605790128c83004460c45f5814e386a1d3c0ad1d3906de0568e98829f02bc0db4063815e018a0a3c0ad1d4101760a7814700ba0e9a2f5c0af015a39921d3c0af1e3d053e0a3805d0092053c78e85551df1053e0a3805d00923c74792814f014e12443b68de70822096c37a895f0cc60a7c8618793191d058e0568e6a829f02b472f4147829e051c02e80490c3e02bc2aa903a829f01740a78147828e0e9c216816300ba17ac2fa85550922104400b86fd0cf917d62f5805d02c602b42f7c5551d1117ae02e80490022309a1d3c16300ba01247e285552081058e0a38257000a164c33385170e5a16840b1842d0182030c208840f0b5a16ac224828b0bd603843a686b70cfd058e02e8015074d051e0a380a700ba0124704855502c5051e02e8017028d0a560578294829f02bc0a74567815e029c6fe44f9815e13e214ec0a7053914360568eac86cb02bc75742a3814e384a0b1c0a71c51051e00a80a70cc1017602e814702c60da428685670866096c1a786db0dae19a4358870901860304127824d119a16b42a9827f05460d94070456780921554264450d828e017402485551e6d13e60538e48897f02b4731414780ba12fc02481470aaa13e2284c0af015a3b3227cc257030e0aac271848b086642dc2f286a689c702bc8394187815e02b476440bd830a061c05e44bf828e017402485550505112e0578e4c8507))))) (q (q (q (ReplayFast.packedGroup 6 0x7e010801f0a36008400f8003000a245c0318711001a2eba031c01f00420014001891714a2018c2378091081a1e7c1d784e7092213ac2a686f90dea388431f85e507b20e242eb8555073a004c7038c7303ce131a00fc01f0042051c010801f029e10ac059809100f20e9c34680ad1d4a097405f85f5035a1cac73988cd00d501e6010801f029e10ac0598091015a3a9412e80bf0bea15340d6872b09d239cc46680f500d70324753404b801a306200fc04b018e10ac057811101660244010902704ba02fc13284410e7217d433486450e56030c06090c3103226ec2d5814502860a1c00f822b08e6041433590f70d3e0a5c30881e5123a178c0e282668097031c215811101660244010804b014201ac06487390bea1e7c33486450e56061c1e58079019a097405f8819137623340d481df0c16067431a81a2819b40a42a78fb480f302cc05780cd022201ac0648091004200140838067033a042408880b302be2c1c663807904d9067681686bd1991061e05080c70856024401080b30222012c03580c9001a17d439581870922153428a86f50da20d3c1b1835f01e606940d381a9017e307c2aa820d1f69061e80c901b0213097446640a18096031c21581110166024401080a10d1a35fc064825d0bea360439588cc8143012c0488021014204240c38d7f0e4a1a120c3c04b004215ec0b8c54d0aaa3eca0b1c97901fa01ec04c4109804235dc7d6857b01e3153c80b40a18096066c0488021000a126438180a11afd012e063842b012200840258f6b04ba1ce42f286690dea430c28a84eb193a122442e8f628097004c063802101e2012c084814d9e9615547b14109818e024401081ad017e3ed42aa90188207119c1f240f18122008434681711afe06b405f404b838a024401080f11ec6012c050c0a10e4a1c4a078c0c7012200840d6800f017e3082063c021018e179a064c46701fa09e406440c781220084057864b0142306a05fc09103a202f632287388143097421989e5036a176a049c2bd0c55024601085230042141c01080bf08563c543cf83af01223c3424884eb0a9a155437c8f131dee18fc1ec83891a6a0e740098c8d0e763b9a048c021017e10ac3cf80b3015e11045498111000a1a341e58d351e26153c77b801300ce3b9c646815f0382041c03cc14101421fec036876e80df003460f402180060014010806f04aa245c05685131bb6377c21482590c9219143798197035a0a72037c021000a024412b807908561ce42fa853d0cd2191435885170e5602f406180c10bfe0664127824d05a609fc11582f5015a01bc76c8e8f0b5616b40638633052e21fa037c72b035a06d453a806f0b563a0203cc021000a02b40578a8100f23a342a78093063215540c34079815e02b4010850901e210cc048825700f2135c1b1872d1216233476940f180420b7a048c0b300420014078840b08561ce42fa879f0cd21ac4395810304b61d5c4dd84410186030405e824f0b560a2c17a8473012204240a680ad0aaa3a3a0a6c005004202cc078842b0f3e040c12d85f50e5626ec20584410e7219a406180c1017a1ac412785ab05161d5c17a847301221744135820f029a02b40748e94829b03c4081825b0bea1cac059842b0f3e1ce43588757049e16ac00280211376102c22086690186030405e828b05ea11cc0488555021317441358021021212fc0568e8f0a9e1b52084c72b0042083c0568e6d01d3119c2e54091853e133c16a8631038a077413280910566178c2f48937062a162447840918d761ae433880e90d8604140a68091007e02843ca41038042058a078c0210bd5024e05680af1d9d0086049802101e2042412c822d0922040c21487490b921a4c35785c1032e09340ce876a845b00840498003000a155414a854d122e02bc3aa8a5f0ea63434009862d0acd04fe23388ce8213008404985550ece03c40848429012613ac37a86d1004215341a8839d000a000c48b813f002629241dc8c7103ce378209fccff0ea60ee2084c021021103c601080930a9a03c42aa82a281e3000c0028917091a1d4c68980131c060834533826c8043024c2aa802081930c5c2e740218192095c0788433004204fc30685e50d4e1d5c057822d0eba0ac437983630e5a242c4668fea845b06b413786430d023faa09fc0f10866032412b8093082e185436d872d0cce27941a885ad0b560304061839b08e60a2c08281430aa21b3433540f1819204fc0788ff10e7214f43228f59035a17fa09fc0c904ae024c20b8739015e1b742a6801321261d4c6d940c981260324219825b004207cc3ac80c5015e324a062c003000a1e4c0f780c48193024c7828497085615343cf8f470e6a0f640098d42818b0a7c12786af0cce1b64061813f06a1024e064822d012610a414183490d62031415590b70a9e0a9c1dc40c5845a024c21482830192000c00289170696040c062869505490d2e0028003122e0a0c34680c912c90a96009876a850708b404984290192132408182590c9216cc32d40938192000c002891708f2024a116c0c90506042436282a504b20d2c14a82ab216e1a9c85c819903c608b416d854f0ea90d2e084825909f2044400180050026159c08386f30e5a245c05780fd14be393c497831904da16a443e87551292182c2a58e510c0618040e7838b0ad90a96053844a8193) (q (ReplayFast.packedGroup 6 0x2a8c5b189df14c6097421987d100521dca036c33d066e09a40c6818f06e6271c4f389c107ba097449985410ee500b60ef8341066e07d42f58001005a00ac2f98533031a14b40c78075147201b406c8423087614e434986d9069e00742de406d96c614cc19e819103160cdc296844504d2298c12e843310d201b43ca407586820cdc0fa85eb000200b401585f30a66063429b818f00ea108c06c815907020cf419b82690a6617841a081c307ba00344f343dd886627040da83731142168c4604159947e10cc50a407583be0d0419b81f50bd600b401585f30a6614940c58537031e03e42238159003a11841bb83dd0b7a165c1a781b500ea1b4c4f385cd13d50566292852d02b117ce292852d143a17cc0acc4b102b117ce00a801d153517ae2f58ad68a7314cc29681990a7211122f5c555162d17a6292818b031a14b409a8133058212ba143c2c3050d179e00a8af48bbb0034513453984a614e22edc9db001a28d22ecc00d13b51726014876280eb0cbc0388075144228e40d789bc80eb06440c580748b7b27a44ef836b166901d643085bd0f2201d43bc45bd8322062c32f45b38a4a06440c5853700fa01fc10c83da82b314cc292818b066e14dc197804502b20b0a2d8c64f0bb1168623f841c8473069411c81a68b2b091405244db88ea136c166430f861e03ea291c2ed03e90b7616e8b1b14ba10cc5ab42dd85ba29542168b2685bb10a42158a6481cb0394003422b885a22d486140e1885a074440c90c3018616b411582dd03ca1a840704145885a051210bc21712e9125601a8753000d08462de8410840308441004493918a1632247c4931cde39942478e6289273d0424a84931e6112d614985228717134c1c584b48b2316447b98f79085a37da2c8c591134e37f22c8c43308563e62270c4e102c9162624185dc87ab0f543a5456588aa043c07b452388ea019228dc3a10721145e0d881968a2706a4339412382463d3a284c4290dc1141e1e684e689f30f4c16b4053807e014a1a3c335068d0d96056836489d300f42c842f780760bda273c03b0c250ad601c82b485f7121417d420184020b2a271c6270c05135e14a8fde899f07dc0ee44cd8426075465043b3801e30ca0fdc1fb076504262148108899316e432444c7806a076a1d9c03507650eee21482590b56103c1dd824c898735b425fc00d181d042601e825902120a8637f86db0541126601b8660892f35d40068c16891b0044600448b8a9e417223cc011182111ce0068c0488e300445eb422183f60882237c369089711344e4440d8dfe1b6c21482a087c71bcc37f43e18022316a1dcc0151ab90e9e0098da08737122442e43718022304a04fc3ff013d0d6620b86fe86ab0d5483185551fad0d562a985511f950d2e1a590710a9e3f5a1a5c5530a963f421a4cd630aa6368219fcf830a963e22192c515070e0d4215ac1ed056a076a169c2d31abd0c860078b96863b15347d94317814e294216fc04b1aed0b4e0068c00857b004c5cf42b1801a313a154c43311990a9e2aa8f8a854b15342aa8fe68547351c0068be8853b24c42b88936852f34cc0068bd6852b10a432340938c0e024c300428d80263472145cfe10a9e421a0c9c6b103250a1e258804485073d742a58f5684ff152c609426784ce3fb42a58fe684cf154c2a79094845b14cc116425584aa3f642a88fec84ab154c2aa907a845b14b421d86b283cf3f8c2a58fdc833b09640844193885219220c3c4290551058e0d68192829f0d54208414b801a2ffa0a3c32f0a5a0cdc16383208043029c0568020828b096c18e4143864a065a08bc00d1835042632286b103321974127410784ae1b0448281a904d6041619f85fe81fb0f341b040cd82ca036a064c00d17f1031e0068d48818b00346b240c1801a2f8205fc00f181102865fa8091801a354a026c28d0099019e0098db0804303f404c816312f21414598401f800a012400f802100ce02b40538e191baa38ec0a58e371bd2096418e85e51c7a1a9c37a90b7082213ac14f84891c66181c2b2839280f334240068bb280cf029c0578e348043007c024800501660084033840b085602b47618e9b04b63afc73082650882179435386f5216e145414f848900f23a2c1568ec70c0e15941c98923070e3aea03cc01f004201240568e611d363b0c12d8067085600141ac8345018a1b6475d86bf190101ae0098d2280cf02b40578ebc8043007c0248021201a0124010801f015e402c21580b3000a4044785844104ca09742f286f50a2a13ac2449009072616541cb855b0e561a8c8894021803e0124057802120da019c219825b20ca01ac7e782ab0b920f8a035c25b086600141ac85a10cce145427580c3022e0f8a010c0af003e0124033825700d6008421580790cc6165434986af0bfe093c0d682ab1e9d01e603c85e50d4e1bd485b84eb0cfd01e67e985c920bd008612b90691f9a10cc2f2802080d7095c00f8049000a01ac21583450b2616843338515218612440628cd880d7095c00f804920d210cc1b880c503e6336a033c0af003e0124794806b0706019c77d82ab07c63cb2033c049003e02bc794806b08560444059800500ce099422086991922057c2d8406b8856007c024806b1e4e3bec2e4825b1e5901ae00f80491e4e3cb412d81f3018a3242031cc3b001a3672010c6a707c1) (ReplayFast.packedGroup 6 0x11840398812888b118422f906081b32d0406c41c1895200ec0e0841e819b1464066443f894e107a21ac6210b190fd60078c3e87bb0f2c1c783a50742156c1b0835d07aa0f6e23b8112878f029c1ccc00921450e2e028838b021e149c2978167066a02921c5c33b06660294294816684db032c136844e86ef1694045434189b20cf6200811280af100c02b433780720642197c4ad0582181a18cc3ff0b290c5e7d082591ed10c061808bec861f05e407b430197f609645ea42cd88ca0d82165c30f02fd0b0e3b68f1f1e7e10cc6f642bf893e0e4a15bc5091f7e10b4704429b89823f1212ec29b04ae0974813429b9ca6096470f4287846e0872136c527021d09a60bc8132825b160c30040cf84f2118440980fb01fe1084067812c808303e407f8481008108d60bc80f8845b09e410ac46706be1c0424185ca840307fc5ec8be704b62eaa0ffc1ff184209745d741ff84b2095c5de41d38026358a0d7c3fb080a05d2026c1af13c1006600c804c839f006410041cd8032136a0e0c0190969019600c806483230064316418f80320f1a0c6c01907e9028e00c80a28317006415b417b80320c620bbc019125505be00c81fe82db00643294159803214c20a4c019125d051e00c81c0824f0064136411d8032128a08ac019057d044e00c82cc80eb0064165407384f206942e5829b08fe1782036c0371115015e02b824080c300cc0bd8b0080bf05e42f8804581f20106148810e807f234c2538005072900b614f84ce803b00dc4c2401b84b219ca00cc019139e006c0088af4803700644e78041003200fc0168019003627fc01785250322062c29681d300fa044c00e8215000602b402f84b10229006e00c8af90a4a06440c6852d031e011405680af062e29e457e84b1028212443b887bb0036273a022c02d003206440c58045144e074c10a8112808b0064016804514f200e403985e8808b0114292852d022201d4258404580322be401681910316063c02283dd053e29e40368ab901ee09e40e980f904d62c2c5138447024e007457e84910e0a1bdc37c872f0cea18fc863811d023e05240b6854d1606083403083af07120e6402185bb046a1d92093c18b003201b455c8191005a074c0a34113805a14940c8818b0a6e00d4093807d04260f6a036c0190336044a016c02d00d9051e2f38a268227085421a4025912a1dfc01287c2805b00b4022818b031a0cdc19782c3087e09a2075c81500861e32016c02d015a01b425484ad028d01b600c806c80eb0064039c01d0bcd01b657c855515a5010607585dc805b00640168af10082006457a801f0226073c00b8ab880830064016807301d600fe513800d139d00b600c801d15ea00444e74019803201d400e80af0316063c01680f704f203e459f826b007e00344ea403f888e06440c5818d066e0cbc51781d315b600fc53e82c30556011412884890d521aac2cd872f0d3a16fc279830102ee1a2c3ad8a9b0082077c0f18a01005601a41d485b280830aac2a981cd0afe05ba01fc03300d900b603a80af067a062c197818f02b203e200cc075015e00640c5818f01f2118400385370a6600741bb803f050e14b400884450a8200ac01683ad008226e201fc075015e00648968444803314dc2998075003a0ddc29c85250322062c19b8341000208b422281d30b6601fc03684a707160a1c00c85a3007e07d22d1c019008306440c68047107a1e7402088e68a730cdc022832f0a720b0c03a80af08421184222854180ea02bc19e819103160cbc0c781d3131d14e60c58075015e063409a8033088910fe19b832f007600f4161410584ae04121eec18b031a00e409a422d80ea02bc19e818b065e063c421815981ee118413d407580ea08b40ac81cf07b902562148094845b01d4024843f02b201d40c5818f0a8203dc13c822d067a0cdc1a0832f149510fe03a8159039e005c56541cf8316063c13c804901ed056603a83530092044a08ac1cf0089044e29985250316063c4d84075845a01d4299852d087e045452c8159148e299c19b833d04c6292412c81130852295a0acca67015a0854524829514ad045608a8539015a01d40c5818d031e168c59d821501ee03e41358447049a1abc37e8413091204d40ac89e7001a28fa2d1c0ad0a83062c0c780f70c7603e208ac337067a098c2968533087e01d429281910316063c08a8a7d150e096c21687950fa221a42a08a710b4612c4022829f049e1a9c85c8853032d168e0848a7a8a8301cc0758854822b01d408a853984ae096c5544115866e0cf4131852d0a6610fc089842b085a2ca2089c18b031a208c43481150226257a03acb330a7206440c585410002176451a80eb00ea074c1528b448a832c7400f80070bb605660c8818b01d600cc0e98072828f051c0c5818d066e0cbc0ac82c5007604ca0a3c525028d14e64ed800f15850a1e14385bd1625111600a8011137910d600b8af487bb005c56142878b7a2c841b689d084d302b409a40298052009c3af41598a4a0cdc296832f058a12bc02240758322062c1ec807e80e7149419b852d065e0a1a036c18b031a0cdc19780b10c6e225a016c337068207d42b4802d03220634002843480c306440c580730f5500b62f5856906820cdc0fa803f0a660cf40c8818d0a6e14b40c785e1005a018400481c307021114134801900da))) (q (q (ReplayFast.packedGroup 6 0x15540e58163003e01241158fbb1e9a03d417ec54d1f8508ae0e58163003e012400181fb1ede1254108c54d1eed072e11581cb04220ed427182fd035a08ac0b1801f04ae17fc30f8691216a1534127829f038e02bc82443b58aaa058a17ec0af0456007c78f422b89060bf40b1801f009215542a685511f7640d481c8213206e075453083b519963aac12c8491045615c217ec48305fa02b400f81b709c606b40b18eb504b219cc1378eb70206153475942fd89c6120c0d681630922007c2aa854d0ae20bf482787531f890bf617e86548ae3084420a448382c6007c0248f1b0a9a155479187531df1068600f80490905058e05681a10d1a007c75685711e3a058c1084571803e06843468ffe8343007c0248f1b003e01240d08483815a3aaa0d0c415003e012481781a1014e017412b84831f760aac12786af0dfa153c81b90350caa1224036448384ae007c024903303f6105c7b786ff035a17fc06190368343007c02480af2061058e00f868d02c602bc81d416389c61a3412b801f02c63ef40fd84171ee21bfc0d685ff018641020b1c68d04ae007c15581a1049e3dc40b186a6834315ec2a7903e827f138c20a8049003e361409f8d87034234da09fc01f0a9a363400f8d8f00923614002817b1b0e120c6b084f31a9a15446c98d3704b206b4339826b04de04fc6c84483803e01246c2800502f615546c341a1803e1a340d085871b11068627184150342007c34680a7045a01746c882570b721cb43878d8e8343007c34681a11a99084605382108343138c0d6868d003e363c01483bf0792063420a82590ce609ac13780a71b220174132890b01d210b40d088a4882b007c1da8d73001a30521dac01f00923ff43468fff000615542a68fa9092a40120e5c01f03950ade5ed800d1a6d017600f805d0423007c1088e2d0092389c002817b1c520adc2aa8e08856f007c0248e27042215c47164211803e0adc718854f1c12084420a8de6856f007c2418e2d056e153c70442b7803e38ac00f83b51bce38bc12c82b68ae3000c27984951bee004c6834483803e0124713800502f638a41da85551c1238ac2798df71bce38bc1fdc26f035a006a1dac01f00b90ade00f82b71bee09bc0d68672856f099400f80491c4e001409384f303f608444c38e2d1a0e38c42e982b70b1224e41da89490ae224f21dac01f0092389c014892d076a38a215bc01f09e638b40248e2706be111c00f82111c622ec420b81b50e321cdc2a285710af9084600f80491c4e242c00f8de7056e01247138211045a37da108c01f0092389c0d6897907f619cc13580e909060e02061c691216a1a4c333842d0422030a271c01f0bce0adc7e09003055617a2231c1e304ca238a15bc01f009240cc00182b7209613cc24a8f750026362a090c4630c42138c09042b7803e17ac6c5800d056d17ae00f80490bd640ca2f4c0ad1d61179e00f80492066001405780ad014e411c7588e2b200617a412786af0dfa179c0bd903d09221044216904c8bcf007c02490332096179c6c585eb8d1a153481e45e7803e412c790801f015a3ac405790472006029c71585e9049e1a9c85c85ff0352004c7ba81a504d6179a2f4c25b2099179e12886af0d4e152c2a7866721721b2c790904d04ae03820b6c01f1df2001400f80491e3605ec00f854f1e4500a61ae800506c20e540b68390804b0094014879100461f320c1c259030517867de8499002635822b2c56501fd142e01581dd03d605ba26ac27901fd060e0da8196827318bc0c1405f815a017a030c52100c1033e2688138815302a4067434786660d1a119c0ab046508d60568234892707f4249447d89a6142a0e0c0b103810d0623e834085e71354179412b844204aa27fcf711f7a13ce0028190887b15547ca428f838606fc14781a68307060c279843c89fb13f427f858a89f71884479440788ee101c089441584b238ba184c5a3085a10cc8004139882a04e20bfc3d309cd04be27d8309025e05fa1d6c5270a5e0eb22eec0171d79176e27b849f077e044a2ecc4a7071d172601b817a8b7b1b6437e81868b77084c01a81d900ae020216ec01f000d016601c8059000d09760da825c83130e3c1c8803b096506160c4818505ba1dba2d9c01717a90ade00f8c2a804f009c2e487a0804f009c01187da85370adc14d8fe88b47387471184291c2d1686334872c8b2b044c28f8521023a16522cdc013172905ae420816b119d165622d80af084109fe13f8c0c82d705ac2d088388aff00dc0c5455f802e301203fc3fb080e01fa2a0c3770b6e059e1728166890f03ec24385ca87ff1364089407787fe01da29cc4dd0875115e5ef854d17c902d607b8457021d01ee27d8533096602d401b807b09a60e4229bc23703f207d2299c4fb1661035601b80d48a6300ac0bc80ad0a6201d408a89508a6300ac103809b00f9117622e855e814700c4051450b89ee0fe408944378062062a119c4370a1504f609e813505ca242203bc077046514b612c81e30e3905261e581488a4b0d7c07c810b0701146603e8319010914264ba8277062603da26dc03d03150bae17580dc899f17142a444b588c2172a02cc039112612ac09b82c100b204ea130c33506760982258c46704f203ec0c085ca89470dcc0da9114869b16041a683731869070625481c10841113e51e88d880e7) (ReplayFast.packedGroup 6 0x108c0d881b3088e107466d81a50e4e283467841b384b219cc0cb86930db20d0c3218423036209ac0d98587135e07ec47e8cb30a9e337a0d9c2590ce6065c34781b10052336c2e684b119e106c613581b119b63294137821519e106c62c38813194209bc67140b781860964195836906be0d0c05b81b304d606c40cb80110d1e1c1c2a485d10ba6105a0d9c2590ce606c60da81ad16f102de061832b06d20d7c1a7843108460d642c0834304b200a413886730e4206a40da81b1036602dc223841d170902de47d86ab0e8a1aa438390a106ae00541c283e9034602dc0fb86e70dde1bb437486f10e4607242a18573045d072635281c90c66167c0f2832303c2194427784e5076e17dc2ab41e58d4a07240f2854f077a143c27784f106061ab20e4c2d103920792138c19b01860cac1b4835f069e108c2c0834304b209ac46a81970d1e1a448508707216a15242a385d10baa174c1f7842d088e0d5c1c280b70dda42dc35a82f504e110b601485cb083a33c220bcb85096a2e2a1afc0c304b20cac36d86d90c8a1ac40cb81990a2e42dc47d81ad03660b4417a81c903ca1a7c2e089fb13ee21fa061c32b191e2ddc0078c890186161c4c640c386e632640148c93068610a436b86fb0e361044223848900223244380835f0a3e121400684b10a1203e462f857b03f612640bc862b0186123a06bc0d7139a14e220ac02908b90ed60088b8886cf00ec058818a86570cac64a802906ce23ec1358415082e0ed400b826f19ba03a467c44178656325412c8367049e0a7c15682ab19f632142aa8ce705ee12b4476436786ce105c2aa8ce6882f0d9c20a8c6b19a20cac3588029006e1034675818b0aa633ea1b3cc950656096466886a7217206640ef8029196e0d9c673803d0212076467584db19f6105465b8c6b0426152c67a43678d5e3344195836719ba16f42c38cea882b3254668832b04b200540098cdd194e161c67585bd0b81103e01a821303b215742c7417582d618840ba84510e1a166408e4367802e00541b343b5994e31ac0fd8cb686cf329c63581fb0aaa32da1b2c36b06850a062d582f5050216c21acc42f06ce0d3a195c32b1b76003462b432b865641fc1ac8f9f03f615547f84359801e315a05ec0bd0bfd0cae62b800d002236ec24c906c85c30b84468431580660212173c3a900390a760068c34853330d40068d9684c714440c140e991f20604074422b802216ca0f4c3d10225074600b8e60836f003c5eb41a19dea003c5f440c38c12030c300418d879e044a0b6c1d10e7a24fa0b1cd4b001a2fb20a2c29912a904fe137810481eb0cac0e1409384d6144a02ec00d1aa900a605784e3082a03d40148093003e012400281631ede3ddc774817b1ee2029c02e80ad1cea124412b801f00923dbc00280931eee05ec7b885551ef23d341ac8654824f09bc00d40f5805203d409f801f02d900a6014841481870b9c3a840298126007c01480c3209213cc30f40c38126007c05680a700ba049c0a284f3209e030c7914145803e024c0568127014e01747e28ef90187051406141279d1213cc75940298342007c0148365015a029c1168126805315c415581a10052024c00f8555031a41241e5903a831b15540d080f5027e00a4049801f036e12240c681cb801a309a0c6c0b30126007c002817b077e0f240c68393209e3c8c1d4856904b210b42318cd2836f072c1e58f1d04ae06dc82041cba09e3c8c12c81b7885a257a0d0c0f5027e007c0248173801a3092079c5530aaa4112014c1730336024c00f80f303420d741b0802906c6111c0db81cb09e602b41168eb320a21c1437b85cd209d072e0d0801f015a08b47448fc70e0a1bdc2e68fc4836f024c00f84ff207d0686049801f009240d42798fba81e705cc00f8049000a15540d080f3205e029c1ca805d082a12241558f1b04ae25144af40f38342007c1b080291ffe029c07982ab00ba06940d48f1d04ae22bc2ff41a1803e0684014850c82e7024c00f8049000a4124818817b09e640ec2aa8fbe82db004c7b940e184d60412049c01f012602bc07a813f001a30a2049c01f0396024c07084e3015a029c11681b7024f017475b8eb51cbe096c21688cd0b721cb2070c0e10126072c205856f003e0014792854d1e3a00a41df83c9031a05b4093817303d21054053822d00ba0b0c4a4825b053903862b88093082a153c2a580c384ae16e437f80f5027e007c07081a90bfe030c0068c2e81c3095c2dc872d003e00140d281a304d609dc139824d0d5e1a9c33390b901c23f1482a81fd03bb22e403a4093882a15c407a813f003e024c0098f78812703d409f801f04b6024c3ab86af0d4e199c85c86cb0026153c2a580ad1dd2038473a409384d610b412d81cb0ade007c2a7854d0a96077437f872d0caa103c2d685ab0912111c30585d10b6a0d842e590431f8e415c1e4809283bb15342a780b308161104216825b039603d400f80050d62093c14f822b00520efc0ee85e11e990776059856f03ba076c11b859d04460ca4195831504c60a72115c01f1e3a105c7de41cb803e01240e5854f1f75072e00f8049082a029c02e800503961914358853f1e35072e00f8049014e017420a90370a9a40bc216825b0ade03d400286ff0e5a19542d6854b0912182c81c83950c36140c300416381ea004c09f40f582c6)) (q (ReplayFast.packedGroup 6 0x7fc2c3855505ea396c7478e8b1d263a1c1b48259002a065c0dc8d1c823b0054695404d83fe049c02685511d09013608e81271cb209c40268e751d0205ac73b86890db61b5c35886fb0e120eec739416b9d0239d42148e591ce609642f286a70dea06ca08ec1271cf6049c02681ff055e105473b8029002a346c2a68e7f0c4205ac0ba821308a2047421a42af83fe155473842719cfa049e0ff82710566049c2a88eb8824f07fc16782af0aa23aa476e81271dc50b3e0ff85511cdd0b0e12c842912bd093612b824c856709c40ff82b30aa23b52159c271009a07fc014845d055f15441674271959e013413882c303fe0acc00b8e9b055e3b0c34986910dfa42d438483ba85eb15342aa8e9085670bd4159854d05f20bee233856085f33b5c0938ea28567153400982b285eb0bd42aa8e8f024e3a1a17ac5551d250bc62148e92823b15641fe811d0c0105d6014817484e309c42c3899c85db0a7c0ef81d685b7003c5c742cf802e3b1a165c5510aaa3a5a061c26b0476264406142b39dbe34b40e8c3d9081d06c61b481b0809b01340e88ec5002e3a0a0e8c04d1576074400b8ebf1d860fec74d42af9d7e3b0c4568e9a83270da40cb404d856601347368e831d6e3b6c7538ee1024f06b412e404d809a39f472c8e751ce63a042148259041e0c44395404d809a3ac472f81ad1d32049c75a404d8586064c0d6804d04de19cc12c82ae809b3a94214804d1789064e76c81931d4214d476c42c3801e2efa159c2b30b0e3b4a159c2b30b0e39ea159c2b305860b2c13782590ce606b42c38ecc8597161c74f42c38b0e3b42159c5871cc90abe0078bd084e3003c5e6421b8346124c14741ff9796398c756821b03fe3b2a100c0f70a0203ea0ffc20103fe16f434986af06723a7212ec42904b20c442e1423b8686266c506422f86d607920cbca0d0b8a065a100cbcb0402086e0088eba84033b24100856283ff07fc73c420188be3b220ffc00f179507a600a8d1882ef1884420847f02ed050e12b814282cb0fe41ff404f89be013c0b241af97e2063600a8b92831313d41ed418580222f4a07cc2cb01f105de2e388390b9d058617884e082bb119c07f4149871e04661e0818c821f0abc12740a5878607a2022c04501fd0106057804080ab091420180550149038e0d6813e81a323dc2ed80e2819f00cc57b83de80872dec0068c60800b14ac00283cb02ba0e3c1ae857708ee13d40c485290701008e1d283a102250066690800d178d00161e5835d0aee11dc223817b02920b6c002801909ce17241ee80b7094e12941c680cf093e101c0b08113030a0f9c20281af078a163c2c5897f03be14dc28082370c2e0464167833305d2159408781c304d605dc0118809040208bc161880f00861e1a011c18500460b0c0de81990d1e1a4439790b50b7e0934184902c8047034402180230402208a068c7990f5a1dec06887ae8047010c01187b882ef05dc0ff8201037a0b0c3f280230f4d07fe4928867124e246c068c2f901a106f612e81fe82ef231c4518785058607fc04385d681470eac03a4005800a05ea00cc3cb0b92028c0ae88f7071e129424f835d0aee11dc08984050b1e162c31285f9003215b205fc8ff1a9901c605f8f5280330064038415d87960d8422a83a5047503760068bd4814709c41e580a306520cd419982b301ba037c17d82ed05ca0bc40ae81bd04360d740bb84010c0a188c089423b86ba0d84232833c84370f2c17d85c9071e12941ae8577022610142c780ed043608ec0d240a384e2028c159c3cb145a15dc15985d9071e134421d42d59ac20b460068c0285670d74516834109b2116421d4271800205ea051c3cb09ce037406f82fb0146059434384df071d08be00685d6844b35940068c0683c300dc00e806d07a6134c1ef85ae839302dc1ce8388816f02dc64681c903c202dc5be80290962003c64e41c98392078405b8cc9044a161c6604225998e32f4214822516f906c62e981b10a9108561df851a83cb10a422541e1816e32fc0088b7c839302dc66141b180521c5c38a86d90e66113c1a74187830e24546504187816e005c65f40c38e361a0c46c40b7816e0cac66a80c304b2061c33981b516fd061e05b826b030e327c1378cd7042a28a20c3c26b016e061c665801518ca07ec47e8cb10a9e334a0c3c26b016e06940d481b1030e31920d8c57b0932334c2a68ccc830f02dc66a80c304b2065c34890b5216e1c24347870706a60cac014800d0962161c66b8ccf0ba6151446685a90a920fcc213842505aa17b430883750dbe1d32090cc6d001a2e2205bc0b7024232ac0078b88824302dc09083b519c1048605b8b89001a31b42bd81fb19fa153c65c40b781860cac12c80b7024206d40c388fb0d4e179421481c91709061e19580c3024206a405b825904d606940c385e5084610a40d8418784d61bd40c341b38b7a1cac1dd4187816e0cac0618121035a06a40d28ca10b0e32941af818682430cac06180b7036604841b981c98b0e2e02090c32b018602dc0d9837303920cac06180b703660dbc12c8673032e1a4485a90b705ea0a7c38486930dfa1b641a888cd0b5a0b542f684cb0c221d1c3a786b90dd60e7c1c185550a9a0e1c15984110222336c6788cf3024233b20e4c429170906ce12c81970d261b6434787070ce609ac01486430686) (ReplayFast.packedGroup 6 0x2eea074c185012e02f4007806b006a2ecc068c42b0b261b6437e8324817b005c1a681ad030a019c0078343017a19cc12c8c46817b09ac13780e91891025e09f855505e2005c09f8555028a06b404b818500d6065c05e82af073203420a2c145027f025c03381ab0566005c0c281ad00d6019c1d983510732003c5da8257085604fc3218681189106ae04b818500d6019c81e835319ce0e646218e410356095c215813f0c861a0484041e984ae10ac1f84097802e025c0c281450aaa0bc42aa81ad001e301412e8c0e828b15541a04097802e0d340358067028a025c007854f0d2230cc62290b5020607a21a9c01720b5061600b818513a6019c03581d1001e30642a68c1e86a3003c5c1434d80ce003c621434380ce0eca1a0c00f1815061600781850aaa300219ec01f1f7d0ce62aa82fc865f096421490f5073a15345c3432b801e3102184c5a3061210ac81140d38116034c1bb4323802e0eca190c37709ba15020a2c0670289033e0bc80ce863f266409d431b878e2e1a188c54d189d0c0e60b90bf18750be62a68c3885b7077c85f42c98922096427582c30dea0a7c85c880d098d0ace0078c2683ef003c5da41b3873a433a0c2c067001e30620a2c00f180d03460078bac80d7034403380130aaa01aa068c01305b6005c1598067028a00640c28a61026e07dc0ef80d1035a0654007868f0d2e15344df819f04d62e6c5d3831f174506160078b94828b00a400b800f002605142c38b9a828b0514009818500ce06cc3c9829f00d61244007846d172e2e3412b82c9173106ce16d855503650bc60078c0283d330646238535189106160f4818505b60e740a28491219e004c29d42db80ce07fe009806b801e2e72033c06705d601aa033c06703fe004c69e849912f5019e1788067095a139c17b82db00d60f340bf81ff002e0bd62a7906685e3019c25684e705ee0b6c03583cd04e207fc00b8fcc80cf01ac03382eb815e15fa033c06703fe01ac24c85dc85b702c40ac403f807e1764229845b0045016e045805b06ed07fe16d86cf03fd0b6e00b806b03fe139c1e6827105b62b7427383cd02fe0bac007854f18710bae01b82f7072e139c1e684ad122e0ddc0658235088e18f47e942db80d607fc25682f7006e02b40bc813c83ff07fc4ce849900d7005c03542af801e2dea146c4731ac505ee2a78ea280d707fc0bd803b007a01ac146417b82f60aba0c2c013153905ee2a7800f030a05ec167c01317450b2e215825721e90abe157827103650abe0ff82ae8567004c19042af80260b6a138c2f7026e15ac197406b80d60014009854f1a55094e1e985bb0039080669c80051a8107fe00b81ff0932019c48841ff80ce003c0098b9083cb02bc0c540ab8156136a033c01703ca06e403340d1801e2e82033c0670932019c0f2815d03fe008c06841ff83d2019c0f2815d0222007c04784550016042c07c41e98026243a0f2c1e500ce1264002800f0026153c5d141e580ce12640d941d388523fd20d9c00f0b35019e03381b3142e2b7408489d2837321741d481f90f2607540f785fd0c3906ce0c28067142e065c56e80370a9e06cc21482d683670f4c5294197801e30120c3c0a708d90616009831a82bb0f24252873e82b7003c6264127815e136a033c067024e267c24c81458026056a093c5870052136c2bf854f03a5019e09380050932161c0334127824e0514833815d1f9a004c2748d9682bb004c6cb801d07a60e5c0ae81f919b5057604b86930db20d348184145805210fc26d84370afe108c0cd8187002606b46b18d8503c61a6c2cb4127824e41ac83284a700da004c6cc412b8046156c27e4127800a161c847411d806a084c0ec40ed830606d41b684ce81af04040a140c3866a08fc16381d6809b00445c74021813209e4010897902ba141459b4019823a00642f781fe8033006402680c301da07fc16580d7023b013400c80c301db0a240ff854d0c52047206bc019009a007c07680d70c4209e404c8201028a23ca076c67b01af0bd40ff40c381da01340ff80d701860134116801881af013400c822d01ad03b600c804d045a398200cc04d024e006407681ff0aaa065c74440ed809a07fc0c280ed002a07ec694836903ca34b2076c55505e211bc74740198366006402681ff01ae030e061854d1d81030e74d885f0fbe09ac0d480c30ce5035e745855503fd030e12c8ec2803301340ff80c30bde07ec00c40c3809a049c0f48127009a06e40ff80d7052a3a842a680c31d45035e093804d003e06e420581ff1d4a153476f81910256083442f87df0cf200042c2826b035204143398ddf04a603b406b82ea81db03b429241b9824e01340ff8555037107a677082951d4d06e674382951d2506ce0938e5f1cc2399c02681ff1cda39ac2aa8e5b0a9a39a4061c85f0fbe06a40614127809a049c0d981b903d23af400a82891a4d07a6093822d009906e60ff85551d1906ce09380730099049e02681ff024e399476885551d1a3a7c12c854d01263b3a0cbc1fb0c71049e02681ff024e161c76280151a5e07ec2aa8e9482d7126c4b94127809a07fc09381fb02d634842c380151d5505ae2a6858702d607ec40d88e103660da40dc8259002a065c3368d2a837307ec00a8d1e83673a6c760817584b2024e3ef809310bd05ae0fd81e91cc1049e0ff85ef009a)))) (q (q (q (ReplayFast.packedGroup 6 0xb6401e81b9056d062606881890a9e2f5a0c4c00d031d03460c482790a9a07ec24c80d084f3062424c854f0a9a3bf208ac03302f20eac2db820b040604520c4c22917ba25341148bdd060a062205ac17904f213541d580b482cb27340b241a18342152c15141a18a96068216ec0711e61068616e81fb03410b7616e8f070aaa126479d42dd8452152c79740e9807203a215bc00b05ba0ada188c4f7095d0c1e11d822917ba25341148bdd060b07ec0078eea85cb155477d42d983ee34ea162cd39045700345ee41898452153c77d4051806605e4028807f09420622058c0af2259016e058805a84530a3c11581fb062103465ef800f1dd9019627a84af0a4e11a202dd12d00b601940684051811605e42db837700a20b94162800b060a032c07b415585ca04f624e82c481a300dc2548179027a0b62028c179005616dc1bb82e500a20b14183807c80b712a402d4065806e12a406885a50452106c0aa806480b7016c16c4311928e153c238430182f2268c2f842fd880611f42bc42f384f2118424342c980222f7a15ec2790be10a3e008898a83ab07543c9423b84763d242a78f068477154c2a58f0283ab07e41d481d510ba07bc179861c841f005c79340a5806e02940118390839308b402ec05d001e004c2a8802d1752155460981d10a9a316a0d6c3e50e5210ac3cb410783a23402074c1070d81017607482bd035a0724038820f03a201740da825d042300346ac420f80e2083c2a68f9c841f06d41b9854d1f4608ec7d041c9835a03a415e821103a200346a641ad81d22fdc5f78bfd00e22fec180820e81d301c407482950a7a0e0c15e81fb03920a3c0d6854d001a3702147c01f08da003468941c980e203a414a853d003e0af41c1854d05920bf40d6c337041a1f7c42f8019051e06a41358491040a06b41d786e503910bf62a68c58859300bc2368191177503a615e81fb01d215340068d8d012609646c740e9857a153461680e901250af603882bd05920c4417e42c98aaa01c41648295057a15340068d6d0af63fd2188c5551eaa3d6c0da837304763d6217ec5551e990b2616485551ac215ec17e42c9801a0af603882bd0aaa2faa15ec55518060a5460740c1852a2ef2038c58700e22f8400780c080e301c406082c903a2003c2c382bc859303042c3802d0591030603881c50b0e03041888f728123074404840c1864201c40e284f301810c86038832103f600342c3832e8643161c03881c518520c4600f80c0841714640d140718416161c2aa80708417161c10585550679082e0cd85550181041e10581790a3103062c38321064a0304083858706562f8400683108657161c195834103f631a46d7839d03f6161c25182591b650d062c381fb173d0cae00685870a9a313c049825918a103062c380c1020f2fd40068d5303a215347cb40c18b0e041c060831183f634f2060c5870181041e017819108da161c188832b020e0cbe2a68db08657161c1954311801a0c42195c1fb1a190c4601781910b0e0c42192c5871ea630240068d670af60a92190c58718523dcc7df800d03f63622181c54f2109083e2de820e85671304159420f8e56083a178cfdf0aa6422a176c01308710b262a8854d21290ace13e84c8855f31142a58c4a84eb003c62d426f8a9a3d5a125c5530879091e2a785551ee215ec81f40e381c63e3c2a58f9484733dec2a58f76846715542a9901c844f154c82941e78aaa06960d281e70a9e422210fc1051c8907de0068bde83e3003462541ad8d261abc0ca82ed04a106ae2a98efc821f095c08741a58aa6079a0cfcd51005a34ea07ac239034a03d410f41978a9e30b20c7c54f1a6506162aa85511f9105de2aa854d0aa23fe20adc5550aa23c1a0a5c54d0aa23d220a1c5550aa23d7208fc5550aa23ee2080c555182503ee2a88bfe81c715442a68fa480d301a400540e183460a3c123858c81af052c6ae409783c642fa035c6830e0901660588058805b025c0168017001e056c2c38c36805b005c07080d7005206b40c2806b00ce00b40b582330b2a14840078c33044e117c0c784ab21b60d6c2118363184e110c623402d81ae00b403381f681c3025c033832b01af005c0d58587001e06b40c280d7187a09bc33982591875035e00781ab102611840bb82f880830aac00c402d805206b40c2806b00ce095c2ff80e30d1e1a4434b90b5008203840808017001e111406b826b03e2092c0cf80350059035e20e80fb0846035a080c041012e019c19540e1830a06b42ff8691216a038c12b809700d6019c2a780e1002e1114518819681c341e483a801702064162020c18501c600a40d6806b00ce06ac2aa8017001e010400c8059095628c411384611fa901060f8804108be107421181430202038407d40418bfe1a4c33b866704ae02cc61e881308c2108c02084210286430c0b4848902022e0408f80fb053e09d428541f18b0e30120d5c09700d6003c00b8555181230d40e88310832f07c400c41458956224c068c0d3064102f603f80ce812f00a400b80d1017a01ac04b800f184a074409fc54d185903a612c8c2e81a3005c04b80bd00d6003c06880e907320744007806b030a019c2a6813f003204dc0ef832f18b104fe1648c5881d300d42a68c390426071c0ec829f03be0c0a068c185012e02f4007806b006a034407481d10a9a) (ReplayFast.packedGroup 6 0x7ec2bd805501e301740b84099803612640fd8fbd003612640cd824680ab006c24c857b03f6015404c80e18a9a3c0a04cc01b093215ec0fd855500ab3bf42a78f348043008423382bc803707ec014801a808b05c4078401b80aa01140928099008a038477f8731035223f4135801b1fd103862aa80e100aa011404c8731035223f4135801b20ed038602280550aaa3cc204cc04500aa0264833854d20b1026602282b7008a015402fc2a500bd011602a8045013219ec070900901df15547d540e181c23ea47da8fb7045e3002070c5551ffe406c80c822f183102660228171008a015405a404580aa0114070809911fa1cc413581a901de04d6172855500363f4a077c731035223f413580191e4e3f2c15582510d4e42e425e905e81c3091404cc04500aa01ac2aa80978a9a3f42035c48b1f95011602a80ef008a025c00c806b0cf615542a68fc31fea0f8c275406b8032155404c821911fa1cc413581a9029e01ac30b80e0813315542a68324812f02641228045012e04d419c854d03a504d619c854d1fee11bc7f740978aaa0116077805502a6011433d80190e6206a447e826b012e006c7ef409791fa09ac15582510d521cbc0088c49188e04d4621404582a6025c022415381de01540a981551f7a0de40d48fdf04b20254603415580aa153c10f415380aa0c8402a828b0a9e40fc622822f210901ae226806b0b7d053e00d8ffa812f05e410c809702cd03be02a80ef08e104d622688d881df155416440978432161410b853080ab025c0778fcd225a015417a40efa25a015404b80ef056d04560ca81bd033103be008854f189d025e09a912d00aa025c0778fab0a9e403a077d12d00aa00dc077813d1fa6153c83740efa25a01547dd854f2069025e8968055012e12342a78a42812f03bc09a912d00aa00dc04b800910ba122408a854f055a00446164115853609f40a7409780aa00dc08a80970b4e0044607813d84b216e420640978a9e0aac008831b012e316208ac115053609f42dc82a11c1232c486186670b8104562a782ab022a09e472a809718f50456827809719a503be8968055008a03bc08a86cf027904568968055022a04f60bd8e8681df04d4896805501de002401b80450d9e04f42a7829b1d1209f45e183f11d1d03be896804500aa03bc08ac4ad022904f675982791bb904d6896805504523bec89680550a9e3caa077c0111786153c5e740e99c2e05b480340458052011203ac21911fa0f4c077833080a33ebc0388fd8808b01140fd8074808b01140a98499008b05540d2822106aa055402881a5003223f41358221008a19ec2a885531f5a04f47f0404581d2055402881a50032011439881a911fa09ac1108399026a15541b84135a03a04d47f140e982aa01440d288fd04d6088433d801902b603a20d2c1fb02ee0556896805503f605520d1c011181d05560aa834b02af154c2a5832482ab0d2c07ec0fd07c1054e0fd8152826b0aac12886a7217215543b08ce881d30554793407584ce0954030c055225901460fd805100c201d407481259f5e155480940e980e23f642a9907a81370b747874061806605e4030821901350186022813500ea068c2768061024901d61828051808a0e64074807500a2054e2bd8176823f047c0a9407583f601d20a9c2331f5901d602284ed00ea069452680750267152c2a78fb880eb07ec03a809982f2026203ac04509da055c0d280751fa2154c8384075834a04d40ab8061008a0c0403a81a3024b12bc29480ce80eb09dc1398179091200cc89681b9053e04cc0a980cb00ea08d4101844707be093c20983af044e0da409241b984d6227c2268ff70aa642620d2c21902f2059a0bbc1770349055e0fd8156834708f4188406189ee01820b3c033062a01f418c81a28137020c03e809b0415055e2b7854b069603f62a78370813302641bc83ab0406070a022c1fb008902d63209008808b011405a802101f902d605a80fd808a055c07e857b02ce06e418e8fac837315ec02e81a482cf01140ab857b03cd055e24c804481fb01142bd823a80a30f341ae805101f901160dc8355037201140ab867b02ce15440d241679fc615347fc4157808a19ec0dc81e6808b06e412a81b9008a059c00c8157064211e40bb88fd089a1c1437f86b104d6154470a824d1f710c960088c0c864300446034167837201140b38156843f0044622416783ce23f4398801904d606a42aa82330556094435786fd043e11344ee81051c8d055e02281b9045223f4135801902b605567868f3b1e7204f62268326826b05e401981550b6d017e2a79074808b02d40bc80330372011402f85b702ce04d40ab813c848b1cc410c80330106091441d4305a25a015413342b780223022156c27900222eea127cfef0aa6425a0dcd12d00aa06e415b8f2b20d6403c8388fd11c720ab412b824f0d4e42e41eb8c38856f06e415b82f3a056154c7d942b784ce08a40dc8037044e09e470885531cad089e1138fc284f3095c21585b90541015601b83d30432015400e41b981a215bc133854b0a9e304c7dc8e151f9207a47f94055810201540d1415582aa04d2032c4b3006e14841e88b0080bf0194257851f00bd059e0bc80330b6e059c09a40458a3a149c23480448343153477640d18ade03420c7c0af05e506260068bd881a315340c480d10342)) (q (ReplayFast.packedGroup 6 0x369a02fc1c90a9636b2027c587000a017c0278db080bf017c2c380610a9636da030c54b052a371a02fc005008736342a58d92806300c40214059866e08343ef8083065a030a029c00d18b500c62c3803107ee00c41688295097d00c600f8031001a161c0028c530a96313a018c00d000a00c4616810918b100c62a58c3102123172017c54b0a9a312a00fc01f005e125a00fc059005e007c00282de803f00bc00f80310a9e35f2018c01f005e153c037402f805e014c00f80310aaa3652029c05300b3155400f4053806200bc04c4031805e007c02c8d3900a6367402f8c67086e00c46cb813d1b09017e12c81e303321a4c32b90bf053e0aac69184ad05ee00ec1cb831e80b300a4017822b00be00bc00f8059086e0a7202cc059001a30d41b38bc880bf007c017805f01a600345e48c25007604f202fc2ab00b2003461d8c2507360b0a02cc2ab01a642fc0f189ac805f00a400f802f00b2017c2aa8d3a80bf07240394059805e007c02c8587000a153c6d84059805e007c02c80050a9e350202cc02f003e00142a7804f9b1a0a546e0402f803e013c017800d0aaa2f7a027c01f005e010e0e4800d00b100be01780050b0e153c158402f805e00142a78742805f0034002802f1296002402f853d032d00be00281c5005e09ac02182950a5a2dfa021c54f18b100be07a81a6803f00bc021804f003e35ca027c00d003e3052017c043092e010c16980f1005e35cc6bd8d77172e34d40da85871af235fc21489e11b0202d42a68d7c805f161c08b80f1005e006419b8060805f062403081110b0e064410687df000200bc04181a9047e0cd44628493040a09840eb83d50bf615b41cb8165009e0eb406f8701088e03a4184870a80c3012c2a6806e808700a40214053803e3612021c043052e0b14029806319fe11b462f80f11a76018419b83ea80c334ec2c38d3d1a6e0064248806080c7161c078809b12c611b40318337003200345ef8b7717b612440d98be680c703c4006845680a7161c05980d100a634f469b82011a76350419b8191003200bc2488c5f00c306cc6a140538166161c031809b00a60cdc0c8820d10be1f7c00c802f04d607dc2488061053e075c11f808280c309443578677001a431c5bb4053816603443a1404380a6010c146858700f201846b3853d1ac101e62c38e0d05663822030c00d0b0e300c29e8c0880a7014c030804300c7051c0fe820904e20574598808f001607ac05140618086014c2c3806100c6341c68682951a2501ce2c38da91b0e0a546d140638b0e07245ce8d871b4607a46d2406180a6010c030825700c501662c38059184d01860308063801a07245da4061801a161c03080711881018629e8093027e309a02fc587176203045db405998820a5462340538086014c04b84db00f2017c14c4053812e010c02c807901da095c030805318cd0186006809305f1016603c805901da0e740308019026e077c165829880c3095c0f9842b0531016602c80ed0e4a018a02fc03d0689010e030807300be03f40218009129603ba07ec06100e60a3402fc05f08da03f44d5829508da048207ec46d00e203c467240ed986600346ca407380c201cc07682d509860a5420c40ef845a017411240ed851a01ce030807301da03bc07881cb1b0d03be07780f182ba051c1388b31028e07f4104803d07560772077c0ef1b460a546d440ef81de003462340ef852a003462040ed812e03b46cb8d9502123672076c09901a6042414e4073839201ca05ac621041a086a039c06100e6025e0b98d8480e70e0c039801914c2083404b80b480e701cc6cb849103663672039c09701260964069405980b2136c00c406180c2161c03980ed1f963f5421f84231fa609642dc872d119a3f3a076c58709b6365426d85870133003461940618b0e02640308d62813302642c3809304b2018a069c00d187502662c38099016b15346cd40998b0e025e2a6800d187101862c3847280bf11b44d74055803601cc02040518cf601060fd80410036161c02a80ef00aa014424640558036017c39881a911fa09ac02a80410b0e04d202fc055003601042c38051012d015602a8731035223f4135804100be19cc12c85550345017e2aa847080ab010402a80110aaa303202ac54d008101462aa8041813201540fd801b015e026400d8051003201042c3805f11fa1cc413581a900c23f2c7f08fdb1fbe06c47de4061820a161c15582510d4e42e43b080b7073202d202fc01b0132010402880190b0e0a2c02f8fcb1fb63f7c2e980ed180d017e2a782ab20fa42141318c4480a3006c03080508083014400d80990b0e3c9c79c805f1e66088447e87311dfa012413581a91e3a3cdc1b48a0d0e321ac4030804104a1014600d809900a2026400d858701a6088439881a901e20d54178825901fa3f847de81931fb503f62a980f3211a064c84140f183563cea069c1fb013205da05acbb5002238ca04cc01b05d607ec00d80210b0e02641a5802102ad02660fd801b0042161c1a581fb004203f203ac29f05b501865188893095605e40a2845b08a6034c25c405f84523c9a02ac01b00a3161c05a402180ea018200dc01b093200840fd80510af6017a010c01b0042006c2bd8055013204940fd80f0824b07ec24c812509ae3eb2092c49903f6011414a83028133006c01080990036) (ReplayFast.packedGroup 6 0x94c00281ae818303c407780c08203005477640fd8a9a07ec07ac0311de10306014806f018103be07780f1805203c4016806103a2071403d820e809f096402740f39ec642fc7c840f1805203cc5ea80f117d903ce110801e81e300a40788221023a071c0ef829f217e2fea078c01f17e62e4c118805d85f60172077c02d08ad03065f9854d17f100c60168014805300a40188067005a2f7c0148031005a15545eb404b805a019c03d8efc806300c40608029009600142af40ed9c22152c70a40e9835a0bb2060c553005203a40bb801701820d52074c5530052012c002808e8197093c2a5854f1fe5012e13f854f009500a602a8beb0aaa00a45f940b388523e42014c0cb17d600a42a9800517fe2fc45e0817f031900a60148bef01962fec0028bf101660632014cbeb019600a40708bf517d6154c5ff857f0319038600285531f123dfc21f84370afe234c2118ca108ea154c0028f89094e04ac0308f85029205ac08d8df881bf10a47ac40d788523e82065cbeb0a9e2fe203dc07b005a005c0db854d005a25dc016806103a2244203dc07b0a9a154413a85510183003c5f48083001e00146258c2302060172027c1c7009e047205fc355005a3c9a05ecefb005a3f5a050c21309d20782029cf611cee3dbc7c08f871f0a37e4650825b00a501c6033801500c208a424c8eea802b00540388289003d01c602480c1009201c45f68659019101c65568049809201c418b8bf91eee3e842c38f9708520fc47ce40718092028403880bd0a9a3dc47c88f8d036a097205ec54d17e5028602486590b0e028405e80bf0cb2042410840bd97de04245fd40718b0e01c47c5404981a6037c05e80cb00923dbc0938f7f02123e12024c0cb009225b406b89a081970cfc2a580ca81bf153406940b980223dfa00ac04101720054060cf630a9a3da205cc015008202e402e8bf31ee2161c7c58f9104b210a41f88f8c817302e40208015017b22447be40b9808215347c180410a9a2692055c00d1aa101fe4ca8d4e80b708c41d88d4e802b010403f8aad03aa010403f80df00b60054175807f01be016c055804112d902ae02080aa802b02ac02480151aa502ae0938f7e80b7010406f807f015602f419f80b901c208e4074854b1f2e03b402d80c081db095c08786af0cce1b8c7d040e98082037c03f80ab067e03847cd805b047202e412b80bd007a03040af81411f4e099437184330cca208c36b82930616446441240ab819e02ac4b740e18772152c00a8d5681bf010403f80d701bb26847b740d782121f2a067c0cf0a96034e4d28f82819f3e24065c01117fd01fe020807f0932058a064c00d1a9501fe2c3804100fe2fd400684991aa5030e0068d5680ff196403f40c19d0a152c73f40bd995a152c65440bb81ae152c0648d56817338042a58e0480ff010405f810904222fea015c02b0e520f9403f8988816b0f4c103858e816710a401b84f8815305e401a407b8aa2023a032c07500da00740f084d300f6019203ac3d3003a01b403a80ce810300141e680bb01020c4c14340a3815a250a000c0010006062a04fc1790e520f6405e409b8aa615547234099879a025e01d83910742033a042c18501e63ef201ac035010a027c03e4095801a0132049c55501c1004e0028012811f005c1fa401380261022041c013001e2ea203cc0ad04d101d629782fc80e7007c0cf406f83f6007a02ac055003d0106020801e80c7032c1c5401b8036007a030c061003e0542030c013003e037202fc2270a9e152c7e440318062154408040319896154c603401f80620a3c00f404d809a35ac2a98dc2809b153c2a58d70808b05c40228fac8063007c018804c80b304cc179404b8aa6316a021c0a9031d00c600f8043006201cc037404380960704025801f0062010c01d805f06fe12ec12c82850819010e01d819b00c209c402f819d00b2010c20684ba80c3359c5ca8d6d1ac20dac12c809506ca10a411789cb036a1b6c36b84490d621c2485b828111f5012e025801f009b00c40088b968097007c018804d0062012c00f806300c201ce00885551739018e018804b003e018c03782ab00222e9405790bf03c62dd421b8553175101be00f804b00620182031c06105560dfc0088ba5173e42fc16181e3091221745ba406180222e52027c1df053e02e2025c01f009600542a58060809700c4025801f009e0186534817500bf00445d2404f8a9a00445ce404b803e00c4027801100962e640848ba4809f00540088ba88093012426d404b8022049c5cf4031802a007e01882c50062012c00f80050aa20b6200fc031003e052c025803105b2013c006854b0401013e2a58be48097007c15180318062125c018801f0096368402785531ac5013e018804b003e013c2ef8092809f36842a58d9a8097007c018804b0aa2013c018809880b3083446180750261013e00f8031009e154c025404f806211cc02c8031009e00342a58c3880b300c400f804a80a70aa42d086e2809f00f40c8404b801a30fa018c0310096007c6c1804f0aa235da027cd83000a152c6be404b8062013c02985510095014e00680050a96307a027c01f0062003461140318062154c0278031003e07246d680050a9e370a027c031003e013c2a981c903e1013e018801f0a9e154c00280528063007c018804f00be013c0e48d6500b2))) (q (q (ReplayFast.packedGroup 6 0x7403082bf023211ac1e7800506f615bc03385e30ab217e42c680770a66013423d8027001202dc0b081e30f16011c04480eb00660fb426281390ee9013600180f901fe0a440c0830d108209ea015c007007e0134015801500a6129424f843b090211d402b801d01f1015e003803f002a00ac02984890846001403383970026037486680b880a70134036838f074a10ec28f848108ea03e2026c0a7088100ae002801300ce00aa01fc4a7015e00fc210841f02b20f3c1e081cd025a15b2017c54f1e9d001e0038037003e00ba025cf530a9e3e5a022cf4d0a9e3dda021cf590a9e3e82017c007006e00bc2a780670026016c00280c2805f004c0338037018d001e0f28007003600ec121854f0036019c009802f00863ddc06b80d305ae0f3406140438036019c00280b500b500be00d806700263e5c00280b8800f07940338013000e006c01780a103ca006c0338013008301042a780c28083031c009402f80ce079400d81f9005e0f34020854f0245010600d80d28077019c0098f531e9a037c00b82d7001a3d3c1e68d488073019c2c880dd12de0a8400b86b11cee3d847c286191bf10096009801100a5001e0ef8067002a07d417782e3000e02bc053801b0b22181c24480250d26045400d806700c200bc06840258cee1bf42088e7b1eca159c7a98ca50556431a003c1f505c60bbc17483330652148c0ef80670316006c0dd86070912129424f8007225a0294297824101020094017c5690039009600d80150026087403e837b001605a408580db004a108c01c854f005e3b9201cce7f1eae3e5c7b482ab0cf900be009854f0aea3d543078f4c800f127c252818b002a00bc003800b042a044c085845501f100be00d813480570f4c01e4015815a00ac017803b002a12b413886cf007207d429182b9027500e60158013005e005417b805704e2019c01d8041046e20ec09a80050242031a00ac013001e004c00a802f0082028405d4033802600446a7808719410056017804100ea046c0178075002a00bc020802b00c201d4019823b03de025c1e683068067019c13881210a0e048a017c013001e010401780611dda15542a68ee500663bc2017c013008200bc08480e3018200ce01581ef042602a2017c013008200bc0198f5102022984109800d00e500ce0198041005e153401c80f5023d00e6020802f00ba004c087801314c2084c01e4033802601040a680ef058200c40e380c8805f071404f8039013e07140848555002600ac0ef8f9101e61c8414f8011001a09ac7be8073022e00cc1ec808b00f2018c2bc402b808a010c00980410052027c01781090aaa00440068f7d005601ca021c01300820114017808f002600bc02280410096047c02680c68083006c0218040809b00bc025801300a200ac0874045805e04c408880450476018411485071df50116098802f002601140338367003604940994045805e01140988111002e004c02f834b0252028c13380cb03d203b4004800d01320132088c131005e004c028800f022104ce0338122826304cc002807500a204c409ac06700b504c6099807500a20014098413382660486033836700360482099c02f0252006c08d4129802602762c3805980220d2a022c02f008a02740948058823700a408d41318aa6005c1d38f8882530114017809d00a200a4094407585ce01d2028c051003d04a67a585531ed90276009806706ce006c7a58011024200147b04045805e02740224127813e047e1378f50813f153c2aa8f8e813b00bc01c408f801e0422015c03302f200ac04f4039823e00e4047802d00a20532047cef70aaa3c3201cc11f003e0184016814c805f00e40ec813703b60aec098802f04260cec0378013011e04a4002809d005206fc1bd8133024e327c6a68f751ede021c1b68782824f01bc01c81d903b604dc15d8131005e084c0478129000a00a419d813300260dec0df809d002e353c65081271f0104ce0098061036a00447c04127810e0dcc3c1408f8026003c009803903b204dc0ed82bb026200bc109806f018100be19d806f0446023c09381d5012e0f3400a802e824f01bc093408f8a9601bc009800f011d04c615a803903b2073c0b7812b80c20056009800f0029049e009800f01c5049628380c68243004c2a780111f06141c061411b8506153c2a98fa4822f02b41874027802600141bd84410b22009c12f88bc8223004c002810f80223d3a084c14304963d42082c00d096d040e6fd85551be503ee1538f5281e3004c060c00d05fd01fe03f80128143001401e4083802600a403fc00504a600f6008807e8053003c00940178022004e0148017002607fc01480170182154404140298052004c06080fb17e500a60378028802703c401e8013005203045ff854b01422fe2078c01b007b00a401e80f1032203c42c38013035e094c0144013802e004c078c0f10a96005c16780f10a9600a40378bf881e300a403780c117fe030400b808281df3db42a88f62811f0054778402f84523cba00bc02900de005c017825317f2196448c402f805e1544014806f01de2fcc0e88322805f00a403780c101de2ffc0e8808e802f00a4017806f0932152c0608c3f002e2ffa017c0c1005d03be060802f055e154462d40c1805201bc060806701dd028600280a1035d03460688ef081df00a40608bd5002a) (ReplayFast.packedGroup 5 0x1447a64007802a000400c8013000e00142aa829b001a0044007800306fa1bd4368834f06c60144001800100121ca425b40078aaa000412a805501f600b477f4003800200a400e8127000e004c001801a803b001c014800100de0402003c0290002001c02a80e2800f15342aa80290002004c00e8127000e006a00ec005005200c4068806f01250016014801f000a009402a800100423d4465181e30039008602a8025000a155464d8f4d073a004c00e8f55120e1b6c3228f5903063d2a00fc005004a0154009801d0052007c2aa8f551e9a326c1ce83a2803f00040098f711f1a0dcc0da87410b2e1a3c21180b30e0e3e2c7c88813141a3e4a00ec013001e000402a801d000b00a402a8001000a038c0128015003e04740e3821303da00d40be82c6803f0014000805501e1001602a8001003e00840248f6300aa007c009854d0009008600f80550002008200fc055000200cc00f890c8067004c0088055002600cc7b081d1019100ce019805500ba004c01e804f1f0900ce0008055002600be00b8f7d03a202aa012c187004900ae00080851ee200b478e4027817e0022012c00100aa029c009839900c2041401682ec800f161c00340038b0e000a011c02d1bd6155403d402183423bc200fc06103a2007677685551dc900267be85551e9d001e0088fd0800b03f40614003802201aa000c0010006001c002801f003a002200fc0130022007c003800107520194057840b0042000c00a80050026003c55d80e11e9d007e003800500060004004c013002200341a4400780060004009809500060004009809d0002000c00a8009074a005c1a580d5000e12ca004c0010006004c4cb80588007000c000806f0026002432c800f019d0026001812a800f0f24166400380de020a000c003000e019c000807e800f000c00080708007000c000c0070002006a003c01b0162007a001c0670026000c00380370081001e033800303ca012c0038391072a01141cb8489219e010a003c0670006004c0038013002200bc0694007879a0102001c013000a019c001801d0079000e00280670026000c01b803c8007001c01f8005002a00ec01c800300560ea41d280150012042c08c83a9074a000c003803f00560e542528023004e019c00a800501ca043408584fb0049009e00280150072002605380d8800700140338013000601b401e4003800e00fc0018013072e0014033848901ba00447bf90cf1f09000e003802b002a00741c88393057e04640df80090ada09242c18603025e000c086810b04da01a2001c003000e00fc0338015004e03dc17080cd068e036a004c013007e00541c88393037e)) (q (ReplayFast.packedGroup 3 0x1540038001002600bc02a8007000600540098011001a002473b81d11a35002602a8007000600140098011001a006400481071bf100667b781d11a990026009800d0022124402a8007000610ac28a90cd0dea0e7436880e71aaa074426640078006000400380090aa6015400c801b002e009c2c3801d1f2a03a412a401d8006000400380550026006400d8017004e161c00e8029001a06b425b401d9f1600b4798401b80aa002400280010136008c081401980aa001c01540098002001c00480171f9500260018007000200a47a880130af60312003c5550aa2001c2c38055002e02f47a74007802615540018007001e) (ReplayFast.packedGroup 1 0x26003c00180010b0e015402d4003800202bc0038003000a047404681ef0015000602a80070006004c0148001002e02447bf40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27273 : (runProg 6 (evenMask 217) (s27273,get4 s27273 0) p27273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h75 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s27273 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5069,(R (R Z7690 u89 89) u98 98),(R u65 Z20 65)⟩,⟨Z1178,Z6066,Z1178,Z1178⟩,⟨(R u112 Z2067 112),(R (R Z6818 u68 68) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7223,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z349 u67 67),Z5272,(R Z7806 u116 116),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z6322,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),Z6937,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3456,(R Z7420 u122 122),Z3456,Z3456⟩⟩,⟨⟨Z565,Z5561,Z565,Z565⟩,⟨(R u32 Z1582 32),(R (R Z6512 u89 89) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),Z7040,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3710,(R (R Z7506 u82 82) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z777,Z5784,Z777,Z777⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z6722 u68 68),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨Z2807,(R Z7126 u89 89),Z2807,Z2807⟩,⟨Z4786,(R Z7599 u116 116),Z4786,Z4786⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5117,(R Z7714 u89 89),(R u3 Z150 3)⟩,⟨Z1198,Z6118,Z1198,Z1198⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z6836 u68 68) u89 89) u122 122),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3248,(R Z7244 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z403,Z5342,Z403,Z403⟩,⟨Z1476,(R Z6376 u82 82),Z1476,Z1476⟩,⟨Z2330,Z6962,Z2330,Z2330⟩,⟨Z3531,(R (R Z7438 u89 89) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z648,Z5610,Z648,Z648⟩,⟨(R u32 Z1633 32),(R (R Z6546 u98 98) u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2474 112),(R Z7072 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3830,(R (R (R Z7525 u82 82) u98 98) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z967,Z5859,Z967,Z967⟩,⟨(R u118 Z1953 118),(R (R Z6742 u68 68) u116 116),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2959,Z7144,Z2959,Z2959⟩,⟨Z4861,(R Z7627 u122 122),Z4861,Z4861⟩⟩⟩,⟨⟨⟨Z261,Z5160,(R (R Z7745 u98 98) u122 122),Z261⟩,⟨(R u96 Z1241 96),(R Z6160 u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6856 u68 68),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3324,(R Z7266 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5379,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1512,Z6420,Z1512,Z1512⟩,⟨(R u48 Z2351 48),(R Z6985 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3613,Z7457,Z3613,Z3613⟩⟩,⟨⟨Z676,Z5658,Z676,Z676⟩,⟨(R u96 Z1655 96),Z6596,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,(R Z7091 u82 82),Z2648,Z2648⟩,⟨Z3866,(R Z7551 u82 82),Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),(R Z5962 u68 68),(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z2006,(R Z6780 u68 68),Z2006,Z2006⟩,⟨Z3032,(R Z7167 u122 122),Z3032,Z3032⟩,⟨Z4932,(R (R Z7646 u98 98) u116 116),Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z295,Z5225,Z7774,Z295⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z6208,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u75 Z2231 75),Z6889,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3399,(R Z7402 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z511,Z5417,Z511,Z511⟩,⟨(R u96 Z1546 96),Z6468,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R Z7006 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3661,(R Z7486 u122 122),Z3661,Z3661⟩⟩,⟨⟨Z719,Z5738,Z719,Z719⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6660 u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2775 118),(R Z7108 u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z4741,(R Z7579 u89 89),Z4741,Z4741⟩⟩,⟨⟨Z1100,(R (R Z6008 u68 68) u116 116),Z1100,Z1100⟩,⟨Z2027,(R (R Z6799 u68 68) u82 82),Z2027,Z2027⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7202 u82 82),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,⟨Z5019,Z7665,Z5019,Z5019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5075,(R Z7697 u89 89),(R u65 Z66 65)⟩,⟨Z1185,Z6088,Z1185,Z1185⟩,⟨(R u112 Z2076 112),(R Z6822 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7228 u98 98),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z356,Z5303,Z7814,Z356⟩,⟨(R u32 Z1431 32),Z6342,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,(R Z6946 u82 82),Z2295,Z2295⟩,⟨Z3464,(R Z7424 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u75 Z594 75),Z5569,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1601 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2456 48),Z7044,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3760,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3760,Z3760⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5791,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6728 u68 68) u122 122),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2833,(R Z7130 u98 98),Z2833,Z2833⟩,⟨Z4803,Z7604,Z4803,Z4803⟩⟩⟩,⟨⟨⟨Z161,Z5127,(R (R Z7727 u89 89) u122 122),Z161⟩,⟨(R u32 Z1209 32),(R Z6128 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2144,(R (R Z6841 u68 68) u98 98),Z2144,Z2144⟩,⟨Z3261,(R Z7249 u98 98),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z437 65),Z5349,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,(R (R Z6390 u82 82) u122 122),Z1482,Z1482⟩,⟨Z2339,Z6967,Z2339,Z2339⟩,⟨Z3555,(R Z7443 u89 89),Z3555,Z3555⟩⟩,⟨⟨Z654,Z5625,Z654,Z654⟩,⟨(R u96 Z1643 96),(R (R Z6558 u98 98) u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R Z7076 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3847,(R Z7532 u82 82),Z3847,Z3847⟩⟩,⟨⟨Z989,Z5866,Z989,Z989⟩,⟨(R u118 Z1960 118),(R Z6747 u68 68),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7149 u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z4873,(R (R Z7633 u89 89) u98 98),Z4873,Z4873⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5174,(R Z7750 u98 98),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),(R Z6178 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2191,(R Z6861 u68 68),Z2191,Z2191⟩,⟨Z3333,(R Z7272 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z491,Z5393,Z491,Z491⟩,⟨Z1516,Z6436,Z1516,Z1516⟩,⟨(R u48 Z2361 48),(R Z6990 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3617,Z7461,Z3617,Z3617⟩⟩,⟨⟨Z680,Z5704,Z680,Z680⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6608 u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7095,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3874,(R Z7563 u82 82),Z3874,Z3874⟩⟩,⟨⟨(R u53 Z1051 53),(R (R Z5976 u68 68) u82 82),(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨Z2014,(R Z6784 u68 68),Z2014,Z2014⟩,⟨(R (R Z3047 u115 115) u121 121),Z7172,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z4945,(R Z7651 u98 98),Z4945,Z4945⟩⟩⟩,⟨⟨⟨Z299,Z5240,(R Z7779 u122 122),Z299⟩,⟨(R (R Z1359 u82 82) u122 122),(R Z6224 u122 122),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨Z2236,Z6894,Z2236,Z2236⟩,⟨Z3420,(R Z7407 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u75 Z544 75),Z5478,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1556 96),(R Z6484 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),Z7015,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3672,(R (R Z7491 u82 82) u98 98),Z3672,Z3672⟩⟩,⟨⟨Z724,Z5744,Z724,Z724⟩,⟨Z1821,(R Z6692 u122 122),Z1821,Z1821⟩,⟨(R u118 (R u114 Z2779 114) 118),(R Z7112 u116 116),(R u118 (R u114 Z2779 114) 118),(R u118 (R u114 Z2779 114) 118)⟩,⟨Z4755,(R Z7584 u89 89),Z4755,Z4755⟩⟩,⟨⟨(R u118 Z1125 118),(R (R Z6020 u68 68) u122 122),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u48 Z2032 48),(R (R Z6805 u68 68) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3109,(R Z7206 u82 82),Z3109,Z3109⟩,⟨Z5057,(R Z7670 u122 122),Z5057,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5091,(R (R Z7702 u89 89) u122 122),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1189,Z6098,Z1189,Z1189⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6827 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3182 u54 54),Z7234,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z365,Z5309,(R (R Z7820 u116 116) u122 122),Z365⟩,⟨(R u96 Z1445 96),(R Z6356 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z6950 u82 82),Z2313,Z2313⟩,⟨Z3493,Z7430,Z3493,Z3493⟩⟩,⟨⟨Z618,Z5581,Z618,Z618⟩,⟨(R u96 Z1605 96),(R Z6532 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),Z7049,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3764,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5832,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6734 u68 68) u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7135 u98 98),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z4816,(R Z7609 u122 122),Z4816,Z4816⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5141,(R Z7734 u98 98),(R u65 Z227 65)⟩,⟨(R u32 Z1218 32),Z6136,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2153,(R (R Z6847 u68 68) u98 98),Z2153,Z2153⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7255 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u65 Z450 65),Z5368,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1486,Z6401,Z1486,Z1486⟩,⟨Z2343,(R Z6972 u98 98),Z2343,Z2343⟩,⟨Z3561,(R (R Z7447 u98 98) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z663,Z5634,Z663,Z663⟩,⟨(R u96 Z1647 96),Z6572,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),(R Z7082 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3854,(R Z7539 u82 82),Z3854,Z3854⟩⟩,⟨⟨Z1002,Z5871,Z1002,Z1002⟩,⟨Z1989,(R (R Z6754 u68 68) u98 98),Z1989,Z1989⟩,⟨Z3005,Z7154,Z3005,Z3005⟩,⟨Z4900,(R (R Z7637 u89 89) u116 116),Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z284,Z5184,(R Z7764 u98 98),Z284⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6190 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2218,(R (R Z6866 u68 68) u122 122),Z2218,Z2218⟩,⟨Z3340,Z7277,Z3340,Z3340⟩⟩,⟨⟨Z501,Z5401,Z501,Z501⟩,⟨(R u32 Z1521 32),Z6448,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R (R Z6995 u98 98) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3632,(R Z7471 u122 122),Z3632,Z3632⟩⟩,⟨⟨Z702,Z5713,Z702,Z702⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6628,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u53 (R u49 Z2698 49) 53),Z7099,(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,⟨Z3878,Z7570,Z3878,Z3878⟩⟩,⟨⟨Z1071,(R (R Z5990 u68 68) u98 98),Z1071,Z1071⟩,⟨Z2018,(R (R Z6790 u68 68) u122 122),Z2018,Z2018⟩,⟨Z3052,(R Z7191 u89 89),Z3052,Z3052⟩,⟨Z4984,Z7656,Z4984,Z4984⟩⟩⟩,⟨⟨⟨Z309,Z5260,Z7793,Z309⟩,⟨(R Z1385 u11 11),(R Z6294 u82 82),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2260 48),(R Z6903 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,Z7411,Z3437,Z3437⟩⟩,⟨⟨(R u75 Z551 75),Z5526,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1561 96),(R (R Z6494 u89 89) u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2410 48),Z7020,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3680,(R Z7497 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R Z746 u11 11),Z5748,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1832,(R Z6708 u122 122),Z1832,Z1832⟩,⟨(R u53 Z2789 53),Z7117,(R u53 Z2789 53),(R u53 Z2789 53)⟩,⟨Z4763,(R Z7589 u98 98),Z4763,Z4763⟩⟩,⟨⟨(R u118 Z1137 118),Z6030,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2045 48),(R Z6809 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u53 Z3120 53),(R (R Z7212 u82 82) u122 122),(R u53 Z3120 53),(R u53 Z3120 53)⟩,⟨Z5061,(R (R Z7675 u116 116) u122 122),Z5061,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u11 11),Z5100,(R (R Z7709 u89 89) u122 122),(R (R u3 Z113 3) u11 11)⟩,⟨Z1193,Z6110,Z1193,Z1193⟩,⟨Z2122,(R (R Z6831 u68 68) u89 89),Z2122,Z2122⟩,⟨Z3222,(R Z7239 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z379,Z5336,Z7851,Z379⟩,⟨(R u96 Z1456 96),(R (R Z6364 u82 82) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2326,(R (R Z6956 u82 82) u122 122),Z2326,Z2326⟩,⟨Z3510,(R (R Z7434 u89 89) u98 98),Z3510,Z3510⟩⟩,⟨⟨Z634,Z5597,Z634,Z634⟩,⟨(R u32 Z1627 32),(R Z6540 u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2468 48),(R Z7068 u82 82),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3800,(R (R Z7521 u82 82) u89 89),Z3800,Z3800⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5854,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1928,(R (R Z6738 u68 68) u98 98),Z1928,Z1928⟩,⟨(R u118 Z2869 118),(R Z7139 u116 116),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z4852,(R Z7615 u122 122),Z4852,Z4852⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5146,(R Z7740 u98 98),(R u65 Z237 65)⟩,⟨(R u96 Z1232 96),(R Z6146 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2169,(R Z6852 u68 68),Z2169,Z2169⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7261,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z475,Z5372,Z475,Z475⟩,⟨Z1502,(R Z6406 u89 89),Z1502,Z1502⟩,⟨Z2347,(R Z6979 u122 122),Z2347,Z2347⟩,⟨Z3589,(R Z7452 u98 98),Z3589,Z3589⟩⟩,⟨⟨Z668,Z5647,Z668,Z668⟩,⟨(R u96 Z1651 96),Z6588,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),(R Z7086 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3859,(R Z7544 u82 82),Z3859,Z3859⟩⟩,⟨⟨Z1014,(R Z5954 u68 68),Z1014,Z1014⟩,⟨Z1996,(R (R Z6758 u68 68) u116 116),Z1996,Z1996⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7159 u116 116),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4914,(R Z7642 u89 89),Z4914,Z4914⟩⟩⟩,⟨⟨⟨Z290,Z5197,Z7769,Z290⟩,⟨Z1316,Z6198,Z1316,Z1316⟩,⟨Z2226,(R (R Z6878 u68 68) u122 122),Z2226,Z2226⟩,⟨Z3392,(R Z7398 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z507,Z5413,Z507,Z507⟩,⟨(R u32 Z1532 32),(R Z6456 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),Z7001,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3639,(R (R Z7476 u116 116) u122 122),Z3639,Z3639⟩⟩,⟨⟨Z706,Z5727,Z706,Z706⟩,⟨Z1796,(R Z6642 u122 122),Z1796,Z1796⟩,⟨(R u118 (R u114 Z2771 114) 118),(R Z7104 u122 122),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,⟨Z3884,(R Z7575 u122 122),Z3884,Z3884⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6000 u68 68),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z2022,(R (R (R Z6795 u68 68) u82 82) u89 89),Z2022,Z2022⟩,⟨Z3077,Z7195,Z3077,Z3077⟩,⟨Z5013,Z7660,Z5013,Z5013⟩⟩⟩,⟨⟨⟨Z341,Z5265,Z7801,Z341⟩,⟨(R u75 Z1406 75),(R Z6306 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2274 112),(R Z6911 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3451,Z7415,Z3451,Z3451⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5547,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1575 32),(R Z6502 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2430 112),(R Z7025 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3701,(R (R Z7502 u82 82) u98 98),Z3701,Z3701⟩⟩,⟨⟨(R u75 Z761 75),Z5764,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6718 u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2796,(R Z7121 u89 89),Z2796,Z2796⟩,⟨Z4774,(R (R Z7594 u98 98) u122 122),Z4774,Z4774⟩⟩,⟨⟨Z1161,Z6050,Z1161,Z1161⟩,⟨(R u112 Z2058 112),(R Z6814 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3134,Z7218,Z3134,Z3134⟩,⟨Z5065,Z7684,Z5065,Z5065⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5070,(R (R (R Z7691 u89 89) u98 98) u116 116),(R u65 Z21 65)⟩,⟨Z1180,Z6070,Z1180,Z1180⟩,⟨(R u112 Z2071 112),(R (R Z6819 u68 68) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7224 u122 122),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z351 u67 67),Z5280,(R Z7807 u116 116),(R Z351 u67 67)⟩,⟨(R u32 Z1425 32),(R Z6326 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),Z6939,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3460,Z7421,Z3460,Z3460⟩⟩,⟨⟨(R Z588 u11 11),Z5562,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1598,(R Z6518 u89 89),Z1598,Z1598⟩,⟨(R u112 Z2435 112),Z7041,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3733,(R Z7508 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5785,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R Z6723 u68 68),Z1871,Z1871⟩,⟨Z2821,(R Z7127 u89 89),Z2821,Z2821⟩,⟨Z4789,Z7601,Z4789,Z4789⟩⟩⟩,⟨⟨⟨Z158,Z5120,(R (R Z7715 u89 89) u122 122),Z158⟩,⟨Z1199,Z6120,Z1199,Z1199⟩,⟨Z2136,(R (R Z6838 u68 68) u89 89),Z2136,Z2136⟩,⟨Z3251,(R (R Z7245 u89 89) u122 122),Z3251,Z3251⟩⟩,⟨⟨(R Z404 u68 68),Z5343,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1477,(R (R Z6378 u82 82) u116 116),Z1477,Z1477⟩,⟨Z2333,Z6963,Z2333,Z2333⟩,⟨Z3533,(R Z7440 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z650,Z5618,Z650,Z650⟩,⟨(R u32 Z1634 32),(R (R Z6548 u98 98) u116 116),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2475 112),Z7073,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3831,(R (R Z7527 u82 82) u98 98),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5861,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1954,(R Z6744 u68 68),Z1954,Z1954⟩,⟨Z2962,Z7145,Z2962,Z2962⟩,⟨Z4863,Z7628,Z4863,Z4863⟩⟩⟩,⟨⟨⟨Z262,Z5162,(R Z7746 u98 98),Z262⟩,⟨(R u96 Z1242 96),Z6164,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z6857 u68 68) u116 116),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3326,(R Z7269 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5380,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1513 u89 89),Z6422,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z6986 u89 89) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3614,(R Z7458 u122 122),Z3614,Z3614⟩⟩,⟨⟨Z677,Z5671,Z677,Z677⟩,⟨(R u96 Z1656 96),Z6600,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7092 u82 82) u122 122),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3868,(R (R Z7553 u82 82) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z5964 u68 68),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z2007,(R Z6781 u68 68),Z2007,Z2007⟩,⟨Z3035,Z7169,Z3035,Z3035⟩,⟨Z4938,(R Z7648 u98 98),Z4938,Z4938⟩⟩⟩,⟨⟨⟨Z296,Z5230,Z7775,Z296⟩,⟨(R (R Z1356 u89 89) u122 122),(R Z6210 u116 116),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2232,(R Z6890 u89 89),Z2232,Z2232⟩,⟨Z3412,(R Z7403 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u75 Z539 75),Z5436,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1547 96),(R Z6472 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2402 48),Z7007,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3665,(R Z7487 u122 122),Z3665,Z3665⟩⟩,⟨⟨Z720,Z5741,Z720,Z720⟩,⟨Z1818,(R (R Z6662 u116 116) u122 122),Z1818,Z1818⟩,⟨(R u118 Z2776 118),Z7109,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4744,(R Z7580 u89 89),Z4744,Z4744⟩⟩,⟨⟨Z1101,(R Z6014 u68 68),Z1101,Z1101⟩,⟨Z2028,(R (R (R Z6800 u68 68) u82 82) u116 116),Z2028,Z2028⟩,⟨Z3105,(R Z7203 u82 82),Z3105,Z3105⟩,⟨Z5020,Z7666,Z5020,Z5020⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z5077,(R Z7698 u89 89),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1186,(R Z6090 u122 122),Z1186,Z1186⟩,⟨Z2083,(R (R Z6823 u68 68) u116 116),Z2083,Z2083⟩,⟨Z3158,Z7230,Z3158,Z3158⟩⟩,⟨⟨Z357,Z5304,(R Z7816 u122 122),Z357⟩,⟨(R u32 Z1432 32),Z6344,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2302,(R Z6947 u82 82),Z2302,Z2302⟩,⟨Z3465,Z7425,Z3465,Z3465⟩⟩,⟨⟨(R u75 Z595 75),Z5570,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1602 96),(R Z6526 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2457 48),Z7045,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3761,(R (R Z7513 u82 82) u89 89),Z3761,Z3761⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5824,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1899,(R Z6729 u68 68),Z1899,Z1899⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7131 u98 98) u116 116),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z4804,Z7605,Z4804,Z4804⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5133,(R Z7729 u89 89),(R u65 Z221 65)⟩,⟨(R u32 Z1212 32),(R Z6130 u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2145,(R (R (R Z6842 u68 68) u98 98) u116 116),Z2145,Z2145⟩,⟨Z3262,(R (R Z7251 u98 98) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u65 Z441 65),Z5360,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,(R (R Z6392 u82 82) u122 122),Z1483,Z1483⟩,⟨Z2340,(R Z6968 u122 122),Z2340,Z2340⟩,⟨Z3557,(R Z7444 u98 98),Z3557,Z3557⟩⟩,⟨⟨Z658,Z5628,Z658,Z658⟩,⟨(R u96 Z1644 96),(R (R Z6560 u98 98) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),Z7078,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3848,(R Z7535 u82 82),Z3848,Z3848⟩⟩,⟨⟨Z992,Z5867,Z992,Z992⟩,⟨(R u118 Z1966 118),(R (R Z6750 u68 68) u82 82),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7150,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4878,(R Z7634 u89 89),Z4878,Z4878⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5176,(R (R Z7755 u98 98) u116 116),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6182,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2200,(R Z6862 u68 68),Z2200,Z2200⟩,⟨Z3335,Z7274,Z3335,Z3335⟩⟩,⟨⟨Z496,Z5394,Z496,Z496⟩,⟨(R Z1517 u89 89),(R Z6438 u122 122),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2362 48),(R Z6992 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3618,(R Z7465 u122 122),Z3618,Z3618⟩⟩,⟨⟨Z693,Z5706,Z693,Z693⟩,⟨(R (R Z1734 u2 2) u33 33),Z6616,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u53 (R u49 Z2692 49) 53),(R Z7096 u89 89),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,⟨Z3875,(R Z7567 u89 89),Z3875,Z3875⟩⟩,⟨⟨(R u53 Z1057 53),(R Z5980 u68 68),(R u53 Z1057 53),(R u53 Z1057 53)⟩,⟨Z2015,(R Z6785 u68 68),Z2015,Z2015⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7188 u82 82),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z4957,Z7652,Z4957,Z4957⟩⟩⟩,⟨⟨⟨Z300,Z5247,(R Z7783 u116 116),Z300⟩,⟨Z1360,Z6228,Z1360,Z1360⟩,⟨Z2242,(R Z6895 u116 116),Z2242,Z2242⟩,⟨Z3433,(R (R Z7408 u82 82) u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u75 Z545 75),Z5505,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1557 96),Z6488,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),(R Z7016 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3675,(R Z7492 u82 82),Z3675,Z3675⟩⟩,⟨⟨Z738,Z5745,Z738,Z738⟩,⟨Z1822,Z6696,Z1822,Z1822⟩,⟨(R u118 Z2780 118),Z7114,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z4757,(R (R Z7585 u89 89) u122 122),Z4757,Z4757⟩⟩,⟨⟨Z1129,(R Z6022 u68 68),Z1129,Z1129⟩,⟨(R u48 Z2039 48),(R Z6806 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z3113 53),(R Z7207 u82 82),(R u53 Z3113 53),(R u53 Z3113 53)⟩,⟨Z5058,Z7671,Z5058,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5092,(R Z7705 u89 89),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1190,Z6100,Z1190,Z1190⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6828 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3184 u54 54),(R Z7235 u122 122),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z374,Z5318,(R Z7827 u122 122),Z374⟩,⟨(R u96 Z1446 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R Z6952 u82 82),Z2314,Z2314⟩,⟨Z3495,(R Z7431 u122 122),Z3495,Z3495⟩⟩,⟨⟨Z621,Z5583,Z621,Z621⟩,⟨(R u96 Z1606 96),(R Z6534 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2462 48),(R Z7050 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3794,(R (R Z7518 u82 82) u89 89),Z3794,Z3794⟩⟩,⟨⟨Z894,Z5836,Z894,Z894⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6735 u68 68),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2840,(R Z7136 u98 98),Z2840,Z2840⟩,⟨Z4821,Z7610,Z4821,Z4821⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5143,(R (R Z7735 u98 98) u116 116),(R u65 Z231 65)⟩,⟨(R u32 Z1219 32),Z6140,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,(R Z6848 u68 68),Z2156,Z2156⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7257,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z459,Z5369,Z459,Z459⟩,⟨Z1490,Z6402,Z1490,Z1490⟩,⟨Z2344,Z6973,Z2344,Z2344⟩,⟨Z3572,(R Z7449 u98 98),Z3572,Z3572⟩⟩,⟨⟨Z665,Z5635,Z665,Z665⟩,⟨(R u96 Z1648 96),Z6574,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),(R Z7083 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3855,(R (R Z7540 u82 82) u116 116),Z3855,Z3855⟩⟩,⟨⟨Z1004,Z5872,Z1004,Z1004⟩,⟨Z1990,(R Z6755 u68 68),Z1990,Z1990⟩,⟨Z3006,(R Z7155 u122 122),Z3006,Z3006⟩,⟨Z4904,(R Z7639 u89 89),Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z285,Z5185,(R Z7765 u98 98),Z285⟩,⟨Z1307,(R Z6192 u89 89),Z1307,Z1307⟩,⟨(R u75 Z2219 75),(R Z6868 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3341,(R (R Z7280 u116 116) u122 122),Z3341,Z3341⟩⟩,⟨⟨Z503,Z5410,Z503,Z503⟩,⟨(R u32 Z1522 32),(R Z6450 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R Z6997 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3633,Z7472,Z3633,Z3633⟩⟩,⟨⟨Z703,Z5715,Z703,Z703⟩,⟨Z1765,(R Z6632 u116 116),Z1765,Z1765⟩,⟨(R u53 (R u49 Z2699 49) 53),Z7100,(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,⟨Z3879,Z7571,Z3879,Z3879⟩⟩,⟨⟨Z1082,(R (R Z5992 u68 68) u98 98),Z1082,Z1082⟩,⟨Z2019,(R Z6791 u68 68),Z2019,Z2019⟩,⟨Z3054,(R Z7192 u98 98),Z3054,Z3054⟩,⟨Z4992,(R Z7657 u122 122),Z4992,Z4992⟩⟩⟩,⟨⟨⟨Z310,Z5261,(R Z7797 u116 116),Z310⟩,⟨(R u75 Z1394 75),Z6298,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2261 48),(R Z6906 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,(R Z7412 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u75 Z554 75),Z5529,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨Z1570,(R (R Z6496 u89 89) u98 98),Z1570,Z1570⟩,⟨(R u48 Z2411 48),Z7021,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3684,(R (R Z7498 u82 82) u122 122),Z3684,Z3684⟩⟩,⟨⟨(R Z747 u11 11),Z5749,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1834,Z6712,Z1834,Z1834⟩,⟨(R u53 Z2790 53),(R (R Z7118 u89 89) u98 98),(R u53 Z2790 53),(R u53 Z2790 53)⟩,⟨Z4767,(R Z7590 u98 98),Z4767,Z4767⟩⟩,⟨⟨(R u118 Z1141 118),Z6032,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2047 48),(R Z6810 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,Z7215,Z3121,Z3121⟩,⟨Z5062,(R Z7677 u116 116),Z5062,Z5062⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5101,(R Z7710 u89 89),(R u3 Z146 3)⟩,⟨Z1195,Z6112,Z1195,Z1195⟩,⟨(R Z2131 u97 97),(R (R Z6832 u68 68) u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3229,(R Z7240 u89 89),Z3229,Z3229⟩⟩,⟨⟨Z382,Z5337,Z382,Z382⟩,⟨(R u96 Z1457 96),(R Z6366 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,Z6959,Z2327,Z2327⟩,⟨Z3512,(R Z7435 u89 89),Z3512,Z3512⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5599,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6541 u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2471 48),Z7069,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3808,(R (R Z7522 u82 82) u98 98),Z3808,Z3808⟩⟩,⟨⟨Z936,Z5855,Z936,Z936⟩,⟨Z1929,(R Z6739 u68 68),Z1929,Z1929⟩,⟨(R u118 Z2870 118),Z7141,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z4854,Z7617,Z4854,Z4854⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5147,(R Z7741 u98 98),(R u65 Z238 65)⟩,⟨(R u96 Z1235 96),(R Z6148 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z6853 u68 68) u122 122),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7262 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z478,Z5374,Z478,Z478⟩,⟨Z1506,(R Z6408 u89 89),Z1506,Z1506⟩,⟨Z2348,Z6980,Z2348,Z2348⟩,⟨Z3595,Z7453,Z3595,Z3595⟩⟩,⟨⟨Z669,Z5649,Z669,Z669⟩,⟨(R u96 Z1652 96),(R Z6590 u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R Z7087 u82 82),Z2645,Z2645⟩,⟨Z3860,(R Z7545 u82 82),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z5956 u68 68),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1999,(R Z6760 u68 68),Z1999,Z1999⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7160 u116 116) u122 122),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4916,(R Z7643 u98 98),Z4916,Z4916⟩⟩⟩,⟨⟨⟨Z291,Z5203,(R Z7770 u116 116),Z291⟩,⟨Z1317,Z6204,Z1317,Z1317⟩,⟨(R u75 Z2228 75),(R Z6880 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3394,(R Z7399 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z508,Z5414,Z508,Z508⟩,⟨(R u32 Z1533 32),Z6458,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),Z7002,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3641,(R Z7477 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z715,Z5733,Z715,Z715⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6644 u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u118 (R u114 Z2772 114) 118),Z7105,(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,⟨Z3885,Z7576,Z3885,Z3885⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z6002 u68 68),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2024,(R (R (R Z6796 u68 68) u82 82) u98 98),Z2024,Z2024⟩,⟨Z3078,(R Z7196 u116 116),Z3078,Z3078⟩,⟨Z5014,(R Z7661 u116 116),Z5014,Z5014⟩⟩⟩,⟨⟨⟨Z346,Z5266,Z7802,Z346⟩,⟨(R Z1408 u89 89),(R Z6310 u98 98),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2275 112),Z6913,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3452,Z7416,Z3452,Z3452⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5548,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1576 32),(R Z6504 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2431 112),(R Z7026 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3703,(R Z7503 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z765,Z5765,Z765,Z765⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R Z6719 u68 68),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨Z2797,(R (R Z7122 u89 89) u116 116),Z2797,Z2797⟩,⟨Z4777,(R Z7596 u98 98),Z4777,Z4777⟩⟩,⟨⟨Z1167,Z6051,Z1167,Z1167⟩,⟨(R u112 Z2061 112),(R (R Z6815 u68 68) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3135,Z7219,Z3135,Z3135⟩,⟨Z5066,(R Z7685 u122 122),Z5066,Z5066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5071,(R (R Z7693 u89 89) u98 98),(R u65 Z28 65)⟩,⟨Z1181,Z6074,Z1181,Z1181⟩,⟨(R u112 Z2073 112),(R Z6820 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3155 u117 117),Z7226,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z352 u67 67),Z5287,(R Z7812 u122 122),(R Z352 u67 67)⟩,⟨(R u32 Z1426 32),Z6334,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R Z6940 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3462,Z7422,Z3462,Z3462⟩⟩,⟨⟨(R Z590 u11 11),Z5563,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1599 96),(R Z6520 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R Z7042 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3756,(R (R Z7509 u82 82) u122 122),Z3756,Z3756⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5786,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u53 Z1874 53),(R Z6724 u68 68),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2822,(R Z7128 u98 98),Z2822,Z2822⟩,⟨Z4790,(R Z7602 u122 122),Z4790,Z4790⟩⟩⟩,⟨⟨⟨Z159,Z5121,(R Z7716 u89 89),Z159⟩,⟨Z1200,Z6124,Z1200,Z1200⟩,⟨Z2139,(R (R Z6839 u68 68) u98 98),Z2139,Z2139⟩,⟨Z3252,(R Z7246 u89 89),Z3252,Z3252⟩⟩,⟨⟨(R Z405 u68 68),Z5345,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1478,(R (R Z6380 u82 82) u116 116),Z1478,Z1478⟩,⟨Z2335,Z6964,Z2335,Z2335⟩,⟨Z3534,(R (R Z7441 u89 89) u122 122),Z3534,Z3534⟩⟩,⟨⟨Z651,Z5621,Z651,Z651⟩,⟨(R u32 Z1636 32),(R Z6556 u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2476 112),Z7074,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3832,(R (R (R Z7528 u82 82) u98 98) u122 122),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5864,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1958 118),(R (R Z6745 u68 68) u122 122),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2965,(R Z7146 u116 116),Z2965,Z2965⟩,⟨Z4867,Z7629,Z4867,Z4867⟩⟩⟩,⟨⟨⟨Z263,Z5167,(R Z7747 u98 98),Z263⟩,⟨(R u96 Z1244 96),Z6168,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z6859 u68 68),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3328,Z7270,Z3328,Z3328⟩⟩,⟨⟨Z486,Z5381,Z486,Z486⟩,⟨(R Z1514 u89 89),Z6424,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2359 48),(R Z6988 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3615,Z7459,Z3615,Z3615⟩⟩,⟨⟨Z678,Z5681,Z678,Z678⟩,⟨(R u96 Z1657 96),Z6602,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7093 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3869,(R (R (R Z7554 u82 82) u116 116) u122 122),Z3869,Z3869⟩⟩,⟨⟨Z1042,(R Z5970 u68 68),Z1042,Z1042⟩,⟨Z2009,(R (R Z6782 u68 68) u89 89),Z2009,Z2009⟩,⟨Z3044,(R Z7170 u122 122),Z3044,Z3044⟩,⟨Z4939,(R (R Z7649 u98 98) u122 122),Z4939,Z4939⟩⟩⟩,⟨⟨⟨Z297,Z5237,(R Z7776 u116 116),Z297⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R Z6221 u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u75 Z2233 75),(R Z6891 u98 98),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3417,(R Z7404 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u75 Z541 75),Z5459,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1548 96),Z6480,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2403 48),Z7009,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3668,(R Z7489 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z721,Z5742,Z721,Z721⟩,⟨Z1819,(R (R Z6664 u116 116) u122 122),Z1819,Z1819⟩,⟨(R u118 (R u114 Z2777 114) 118),Z7110,(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,⟨Z4746,(R Z7581 u89 89),Z4746,Z4746⟩⟩,⟨⟨(R Z1119 u54 54),(R Z6016 u68 68),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2029,(R (R Z6802 u68 68) u82 82),Z2029,Z2029⟩,⟨(R u53 Z3107 53),(R (R Z7204 u82 82) u89 89),(R u53 Z3107 53),(R u53 Z3107 53)⟩,⟨Z5022,(R Z7667 u116 116),Z5022,Z5022⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5078,(R (R Z7699 u89 89) u116 116),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1187,(R Z6092 u122 122),Z1187,Z1187⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6825 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3164,Z7231,Z3164,Z3164⟩⟩,⟨⟨Z359,Z5305,Z7817,Z359⟩,⟨(R u96 Z1440 96),Z6346,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2310,(R (R Z6948 u82 82) u89 89),Z2310,Z2310⟩,⟨Z3488,Z7427,Z3488,Z3488⟩⟩,⟨⟨(R u75 Z601 75),Z5574,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1603 96),(R Z6528 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2458 48),Z7046,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3762,(R (R Z7514 u82 82) u89 89),Z3762,Z3762⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5825,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,(R Z6731 u68 68),Z1906,Z1906⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7133 u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z4806,(R Z7606 u116 116),Z4806,Z4806⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5139,(R (R Z7730 u89 89) u122 122),(R u65 Z225 65)⟩,⟨(R u32 Z1215 32),(R Z6132 u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2146,(R (R Z6844 u68 68) u98 98),Z2146,Z2146⟩,⟨Z3264,(R Z7253 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5362,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1484,(R Z6396 u82 82),Z1484,Z1484⟩,⟨Z2341,Z6970,Z2341,Z2341⟩,⟨Z3559,(R Z7445 u98 98),Z3559,Z3559⟩⟩,⟨⟨Z659,Z5629,Z659,Z659⟩,⟨(R u96 Z1645 96),(R Z6564 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),(R Z7079 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3849,(R (R Z7536 u82 82) u122 122),Z3849,Z3849⟩⟩,⟨⟨Z993,Z5869,Z993,Z993⟩,⟨(R Z1972 u98 98),(R Z6752 u68 68),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7151,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4885,(R Z7635 u89 89),Z4885,Z4885⟩⟩⟩,⟨⟨⟨Z281,Z5177,(R (R (R Z7756 u98 98) u116 116) u122 122),Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6184,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R (R Z6863 u68 68) u116 116),Z2203,Z2203⟩,⟨Z3337,(R Z7275 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z499,Z5396,Z499,Z499⟩,⟨(R Z1518 u89 89),(R Z6440 u122 122),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2363 48),(R Z6993 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3619,(R Z7468 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z695,Z5707,Z695,Z695⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6620 u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u53 (R u49 Z2693 49) 53),(R Z7097 u98 98),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,⟨Z3876,(R Z7568 u98 98),Z3876,Z3876⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z5984 u68 68),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2016,(R Z6786 u68 68),Z2016,Z2016⟩,⟨(R Z3050 u115 115),Z7189,(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4969,Z7653,Z4969,Z4969⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5253,(R (R Z7784 u116 116) u122 122),(R u3 Z305 3)⟩,⟨Z1373,Z6230,Z1373,Z1373⟩,⟨(R u48 Z2248 48),(R Z6898 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3434,(R Z7409 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u75 Z548 75),Z5511,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1559 96),Z6490,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),Z7018,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3677,(R Z7493 u82 82),Z3677,Z3677⟩⟩,⟨⟨Z739,Z5746,Z739,Z739⟩,⟨Z1828,Z6700,Z1828,Z1828⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7115 u122 122),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z4758,(R Z7587 u89 89),Z4758,Z4758⟩⟩,⟨⟨(R u118 Z1130 118),(R Z6026 u68 68),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u48 Z2041 48),(R (R Z6807 u68 68) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u53 Z3114 53),(R Z7208 u82 82),(R u53 Z3114 53),(R u53 Z3114 53)⟩,⟨Z5059,Z7672,Z5059,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5095,(R (R Z7706 u89 89) u116 116),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1191,Z6102,Z1191,Z1191⟩,⟨Z2110,(R (R (R Z6829 u68 68) u89 89) u98 98),Z2110,Z2110⟩,⟨(R Z3207 u122 122),Z7237,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z377,Z5330,Z7829,Z377⟩,⟨(R u96 Z1450 96),(R (R Z6360 u82 82) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R (R Z6953 u82 82) u116 116),Z2315,Z2315⟩,⟨Z3496,Z7432,Z3496,Z3496⟩⟩,⟨⟨Z622,Z5585,Z622,Z622⟩,⟨(R u96 Z1607 96),(R Z6536 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2465 48),Z7051,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3797,(R (R (R Z7519 u82 82) u89 89) u122 122),Z3797,Z3797⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5849,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6736 u68 68),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2864 u54 54),Z7137,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z4831,Z7611,Z4831,Z4831⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5144,(R Z7737 u98 98),(R u65 Z232 65)⟩,⟨(R u32 Z1221 32),Z6142,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2159,(R Z6849 u68 68),Z2159,Z2159⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7258,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z471,Z5370,Z471,Z471⟩,⟨Z1500,Z6403,Z1500,Z1500⟩,⟨Z2345,Z6975,Z2345,Z2345⟩,⟨Z3578,(R (R Z7450 u98 98) u122 122),Z3578,Z3578⟩⟩,⟨⟨Z666,Z5636,Z666,Z666⟩,⟨(R u96 Z1649 96),(R Z6578 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3856,(R Z7542 u82 82),Z3856,Z3856⟩⟩,⟨⟨Z1005,(R Z5875 u68 68),Z1005,Z1005⟩,⟨Z1993,(R Z6756 u68 68),Z1993,Z1993⟩,⟨Z3009,Z7156,Z3009,Z3009⟩,⟨Z4910,(R (R Z7640 u89 89) u122 122),Z4910,Z4910⟩⟩⟩,⟨⟨⟨Z286,Z5186,(R (R Z7767 u98 98) u122 122),Z286⟩,⟨Z1310,(R Z6193 u98 98),Z1310,Z1310⟩,⟨(R u75 Z2224 75),(R (R Z6870 u68 68) u116 116),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3375,(R Z7287 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z504,Z5411,Z504,Z504⟩,⟨(R u32 Z1523 32),(R Z6452 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R (R Z6998 u98 98) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3635,Z7473,Z3635,Z3635⟩⟩,⟨⟨Z704,Z5716,Z704,Z704⟩,⟨(R u3 Z1774 3),Z6640,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u53 (R u49 Z2700 49) 53),(R Z7101 u116 116),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,⟨Z3880,(R Z7572 u116 116),Z3880,Z3880⟩⟩,⟨⟨(R Z1089 u81 81),(R Z5994 u68 68),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2020,(R (R Z6793 u68 68) u82 82),Z2020,Z2020⟩,⟨Z3067,Z7193,Z3067,Z3067⟩,⟨Z5002,Z7658,Z5002,Z5002⟩⟩⟩,⟨⟨⟨Z320,Z5263,Z7799,Z320⟩,⟨(R u75 Z1396 75),Z6299,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2269 112),(R Z6907 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3445,(R Z7413 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u75 Z557 75),Z5537,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1573 32),(R Z6498 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2428 112),(R Z7023 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3697,(R Z7500 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z748,Z5750,Z748,Z748⟩,⟨Z1840,(R Z6713 u68 68),Z1840,Z1840⟩,⟨(R u53 Z2791 53),(R Z7119 u89 89),(R u53 Z2791 53),(R u53 Z2791 53)⟩,⟨Z4769,(R (R Z7591 u98 98) u116 116),Z4769,Z4769⟩⟩,⟨⟨(R Z1142 u82 82),Z6042,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R u48 Z2048 48),(R Z6811 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u53 Z3125 53),(R Z7216 u89 89),(R u53 Z3125 53),(R u53 Z3125 53)⟩,⟨Z5063,(R Z7682 u122 122),Z5063,Z5063⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5105,(R Z7711 u89 89),(R u3 Z147 3)⟩,⟨Z1196,(R Z6114 u82 82),Z1196,Z1196⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R Z6833 u68 68) u89 89) u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3234,(R Z7241 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z400 u68 68),Z5339,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1458 96),(R Z6368 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2328,(R Z6960 u89 89),Z2328,Z2328⟩,⟨Z3521,(R Z7436 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5601,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),(R Z6542 u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2472 112),Z7070,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3823,(R (R Z7523 u82 82) u98 98),Z3823,Z3823⟩⟩,⟨⟨(R u3 Z944 3),Z5856,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1931,(R Z6740 u68 68),Z1931,Z1931⟩,⟨(R Z2891 u116 116),(R Z7142 u122 122),(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z4859,(R Z7619 u116 116),Z4859,Z4859⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5148,(R (R Z7742 u98 98) u116 116),(R u65 Z239 65)⟩,⟨(R u96 Z1236 96),Z6156,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2184 u98 98),(R Z6854 u68 68),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7264,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5375,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1507,(R Z6412 u98 98),Z1507,Z1507⟩,⟨(R u48 Z2349 48),(R (R Z6982 u89 89) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3596,Z7454,Z3596,Z3596⟩⟩,⟨⟨Z670,Z5651,Z670,Z670⟩,⟨(R u96 Z1653 96),(R Z6592 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,(R Z7088 u82 82),Z2646,Z2646⟩,⟨Z3861,(R (R Z7546 u82 82) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z5958 u68 68),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2001,(R (R Z6761 u68 68) u122 122),Z2001,Z2001⟩,⟨(R Z3024 u51 51),(R Z7161 u116 116),(R Z3024 u51 51),(R Z3024 u51 51)⟩,⟨Z4926,(R Z7644 u98 98),Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z293,Z5211,Z7772,Z293⟩,⟨Z1327,Z6205,Z1327,Z1327⟩,⟨Z2229,(R (R Z6882 u68 68) u122 122),Z2229,Z2229⟩,⟨Z3395,(R (R Z7400 u82 82) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z509,Z5415,Z509,Z509⟩,⟨(R u32 Z1534 32),Z6460,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),(R Z7003 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3644,(R Z7478 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z716,Z5735,Z716,Z716⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6648,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u118 (R u114 Z2773 114) 118),Z7106,(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,⟨Z3886,Z7577,Z3886,Z3886⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z6004 u68 68),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2025,(R (R Z6797 u68 68) u82 82),Z2025,Z2025⟩,⟨(R (R Z3099 u116 116) u122 122),Z7198,(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,⟨Z5016,Z7663,Z5016,Z5016⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5267,(R Z7804 u116 116),(R Z347 u67 67)⟩,⟨(R u32 Z1418 32),Z6314,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2279 112),(R Z6914 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3454,(R Z7417 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5550,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1578 32),(R Z6506 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2432 112),(R Z7031 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3704,(R Z7504 u82 82),Z3704,Z3704⟩⟩,⟨⟨(R u75 Z767 75),Z5767,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R Z6720 u68 68) u89 89),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R u53 Z2801 53),(R Z7124 u89 89),(R u53 Z2801 53),(R u53 Z2801 53)⟩,⟨Z4779,Z7597,Z4779,Z4779⟩⟩,⟨⟨Z1175,Z6054,Z1175,Z1175⟩,⟨(R u112 Z2064 112),(R Z6816 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3141,Z7220,Z3141,Z3141⟩,⟨Z5067,(R (R Z7688 u89 89) u98 98),Z5067,Z5067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5072,(R (R (R Z7694 u89 89) u98 98) u122 122),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1184,Z6076,Z1184,Z1184⟩,⟨(R u112 Z2074 112),(R Z6821 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7227 u89 89),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z354,Z5298,Z7813,Z354⟩,⟨(R u32 Z1430 32),(R Z6338 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R Z6943 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3463,(R Z7423 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z591,Z5565,Z591,Z591⟩,⟨(R u96 Z1600 96),(R (R Z6522 u89 89) u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2437 112),(R Z7043 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3759,(R Z7511 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5787,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u53 Z1879 53),(R Z6727 u68 68),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2823,(R Z7129 u98 98),Z2823,Z2823⟩,⟨Z4792,Z7603,Z4792,Z4792⟩⟩⟩,⟨⟨⟨Z160,Z5126,(R (R (R Z7720 u89 89) u116 116) u122 122),Z160⟩,⟨(R u32 Z1203 32),(R Z6126 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2142,(R (R Z6840 u68 68) u98 98),Z2142,Z2142⟩,⟨Z3260,(R Z7248 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5348,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1480,(R Z6388 u82 82),Z1480,Z1480⟩,⟨Z2338,(R Z6965 u116 116),Z2338,Z2338⟩,⟨Z3553,(R Z7442 u89 89),Z3553,Z3553⟩⟩,⟨⟨Z652,Z5622,Z652,Z652⟩,⟨(R u32 Z1642 32),(R (R Z6557 u98 98) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),Z7075,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3842,(R Z7531 u82 82),Z3842,Z3842⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5865,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1959,(R Z6746 u68 68),Z1959,Z1959⟩,⟨(R (R Z2967 u50 50) u57 57),Z7148,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z4869,(R Z7631 u122 122),Z4869,Z4869⟩⟩⟩,⟨⟨⟨Z267,Z5173,(R (R Z7748 u98 98) u116 116),Z267⟩,⟨(R u96 Z1245 96),Z6174,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,(R (R Z6860 u68 68) u122 122),Z2189,Z2189⟩,⟨Z3331,Z7271,Z3331,Z3331⟩⟩,⟨⟨Z488,Z5383,Z488,Z488⟩,⟨(R Z1515 u89 89),(R Z6428 u116 116),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2360 48),(R (R Z6989 u89 89) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3616,Z7460,Z3616,Z3616⟩⟩,⟨⟨Z679,Z5684,Z679,Z679⟩,⟨(R u96 Z1658 96),Z6604,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7094 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3873,(R (R Z7561 u82 82) u122 122),Z3873,Z3873⟩⟩,⟨⟨(R u53 Z1046 53),(R (R Z5974 u68 68) u82 82),(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨Z2010,(R (R Z6783 u68 68) u98 98),Z2010,Z2010⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7171 u122 122),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z4942,(R Z7650 u98 98),Z4942,Z4942⟩⟩⟩,⟨⟨⟨Z298,Z5238,Z7778,Z298⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R Z6222 u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u75 Z2235 75),Z6892,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3418,(R (R Z7405 u82 82) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u75 Z542 75),Z5464,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1549 96),(R Z6482 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),(R Z7010 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3671,(R (R Z7490 u82 82) u89 89),Z3671,Z3671⟩⟩,⟨⟨Z723,Z5743,Z723,Z723⟩,⟨Z1820,(R Z6672 u116 116),Z1820,Z1820⟩,⟨(R u118 (R u114 Z2778 114) 118),Z7111,(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,⟨Z4751,(R (R Z7582 u89 89) u116 116),Z4751,Z4751⟩⟩,⟨⟨Z1124,(R (R Z6018 u68 68) u122 122),Z1124,Z1124⟩,⟨Z2030,(R (R (R Z6803 u68 68) u82 82) u122 122),Z2030,Z2030⟩,⟨Z3108,(R (R Z7205 u82 82) u98 98),Z3108,Z3108⟩,⟨Z5053,Z7669,Z5053,Z5053⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5081,(R Z7701 u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1188,Z6096,Z1188,Z1188⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6826 u68 68) u122 122),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3181,(R Z7232 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z360,Z5306,(R Z7819 u116 116),Z360⟩,⟨(R u96 Z1444 96),(R Z6352 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R (R Z6949 u82 82) u98 98),Z2312,Z2312⟩,⟨Z3489,(R Z7428 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z617 u68 68),Z5576,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1604 96),(R Z6530 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2460 48),(R Z7047 u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3763,(R (R Z7515 u82 82) u89 89),Z3763,Z3763⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5827,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6733 u68 68),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7134 u98 98) u122 122),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z4812,Z7608,Z4812,Z4812⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5140,(R Z7733 u98 98),(R u65 Z226 65)⟩,⟨(R u32 Z1216 32),Z6134,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2150,(R (R (R Z6845 u68 68) u98 98) u122 122),Z2150,Z2150⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7254 u98 98) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5363,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1485,(R Z6400 u82 82),Z1485,Z1485⟩,⟨Z2342,(R Z6971 u89 89),Z2342,Z2342⟩,⟨Z3560,(R Z7446 u98 98),Z3560,Z3560⟩⟩,⟨⟨Z660,Z5631,Z660,Z660⟩,⟨(R u96 Z1646 96),(R Z6568 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),Z7080,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3852,(R Z7538 u82 82),Z3852,Z3852⟩⟩,⟨⟨Z999,Z5870,Z999,Z999⟩,⟨Z1977,(R (R Z6753 u68 68) u89 89),Z1977,Z1977⟩,⟨Z2999,(R Z7152 u116 116),Z2999,Z2999⟩,⟨Z4886,(R Z7636 u89 89),Z4886,Z4886⟩⟩⟩,⟨⟨⟨Z282,Z5183,(R (R Z7763 u98 98) u122 122),Z282⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6186,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2217,(R Z6865 u68 68),Z2217,Z2217⟩,⟨Z3339,Z7276,Z3339,Z3339⟩⟩,⟨⟨Z500,Z5400,Z500,Z500⟩,⟨Z1519,Z6444,Z1519,Z1519⟩,⟨(R u48 Z2364 48),(R Z6994 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3620,Z7470,Z3620,Z3620⟩⟩,⟨⟨Z697,Z5712,Z697,Z697⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6624,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u53 (R u49 Z2694 49) 53),Z7098,(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,⟨Z3877,Z7569,Z3877,Z3877⟩⟩,⟨⟨Z1070,(R (R Z5986 u68 68) u89 89),Z1070,Z1070⟩,⟨Z2017,(R Z6789 u68 68),Z2017,Z2017⟩,⟨(R (R Z3051 u115 115) u121 121),Z7190,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4981,(R Z7654 u116 116),Z4981,Z4981⟩⟩⟩,⟨⟨⟨Z308,Z5259,(R Z7791 u122 122),Z308⟩,⟨Z1375,Z6232,Z1375,Z1375⟩,⟨(R u48 Z2255 48),Z6902,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3436,(R Z7410 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u75 Z550 75),Z5514,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1560 96),Z6492,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2409 48),(R Z7019 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3679,(R (R Z7495 u82 82) u116 116),Z3679,Z3679⟩⟩,⟨⟨Z740,Z5747,Z740,Z740⟩,⟨Z1830,(R Z6704 u122 122),Z1830,Z1830⟩,⟨Z2787,Z7116,Z2787,Z2787⟩,⟨Z4761,(R Z7588 u98 98),Z4761,Z4761⟩⟩,⟨⟨(R u118 Z1131 118),(R Z6028 u68 68),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2044 48),(R (R Z6808 u68 68) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3115,(R Z7211 u82 82),Z3115,Z3115⟩,⟨Z5060,(R Z7674 u116 116),Z5060,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5097,(R Z7708 u89 89),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1192,Z6104,Z1192,Z1192⟩,⟨Z2116,(R (R Z6830 u68 68) u89 89),Z2116,Z2116⟩,⟨Z3211,(R (R Z7238 u89 89) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z378,Z5332,(R Z7839 u116 116),Z378⟩,⟨(R u96 Z1452 96),(R (R Z6362 u82 82) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2319,(R Z6955 u82 82),Z2319,Z2319⟩,⟨Z3500,Z7433,Z3500,Z3500⟩⟩,⟨⟨Z628,Z5588,Z628,Z628⟩,⟨(R u96 Z1608 96),(R Z6538 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2466 48),Z7052,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3799,(R (R Z7520 u82 82) u89 89),Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5851,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R (R Z6737 u68 68) u89 89),Z1924,Z1924⟩,⟨(R Z2866 u54 54),Z7138,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z4849,Z7614,Z4849,Z4849⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5145,(R (R Z7738 u98 98) u122 122),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z6144,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2166,(R (R Z6850 u68 68) u116 116),Z2166,Z2166⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7259 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z472,Z5371,Z472,Z472⟩,⟨Z1501,Z6404,Z1501,Z1501⟩,⟨Z2346,(R Z6976 u116 116),Z2346,Z2346⟩,⟨Z3579,(R Z7451 u98 98),Z3579,Z3579⟩⟩,⟨⟨Z667,Z5637,Z667,Z667⟩,⟨(R u96 Z1650 96),(R Z6580 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R (R Z7085 u82 82) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3857,(R (R Z7543 u82 82) u122 122),Z3857,Z3857⟩⟩,⟨⟨Z1010,Z5879,Z1010,Z1010⟩,⟨Z1994,(R Z6757 u68 68),Z1994,Z1994⟩,⟨Z3018,Z7157,Z3018,Z3018⟩,⟨Z4911,(R Z7641 u89 89),Z4911,Z4911⟩⟩⟩,⟨⟨⟨Z289,Z5189,(R Z7768 u98 98),Z289⟩,⟨Z1315,(R Z6194 u98 98),Z1315,Z1315⟩,⟨(R u75 Z2225 75),(R (R (R Z6871 u68 68) u116 116) u122 122),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3378,Z7289,Z3378,Z3378⟩⟩,⟨⟨Z506,Z5412,Z506,Z506⟩,⟨(R u32 Z1531 32),(R Z6454 u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R Z6999 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3637,(R Z7475 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z705,Z5720,Z705,Z705⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6641 u122 122),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R u53 Z2705 53) u54 54),Z7103,(R (R u53 Z2705 53) u54 54),(R (R u53 Z2705 53) u54 54)⟩,⟨Z3881,Z7574,Z3881,Z3881⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z5996 u68 68),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2021,(R (R Z6794 u68 68) u82 82),Z2021,Z2021⟩,⟨Z3075,Z7194,Z3075,Z3075⟩,⟨Z5007,Z7659,Z5007,Z5007⟩⟩⟩,⟨⟨⟨Z336,Z5264,(R Z7800 u122 122),Z336⟩,⟨(R u75 Z1403 75),Z6302,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2273 112),Z6910,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3447,Z7414,Z3447,Z3447⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5543,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1574 32),(R Z6500 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2429 112),(R (R Z7024 u116 116) u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3699,(R (R Z7501 u82 82) u89 89),Z3699,Z3699⟩⟩,⟨⟨(R Z749 u11 11),Z5751,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6717 u68 68) u82 82),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2795,(R Z7120 u89 89),Z2795,Z2795⟩,⟨Z4773,(R Z7593 u98 98),Z4773,Z4773⟩⟩,⟨⟨Z1148,Z6049,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R (R Z6812 u68 68) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3128 u57 57),(R Z7217 u98 98),(R Z3128 u57 57),(R Z3128 u57 57)⟩,⟨Z5064,Z7683,Z5064,Z5064⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5110,(R (R Z7712 u89 89) u116 116),(R u3 Z149 3)⟩,⟨Z1197,(R Z6116 u82 82),Z1197,Z1197⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6835 u68 68) u89 89),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3235,(R (R Z7242 u89 89) u116 116),Z3235,Z3235⟩⟩,⟨⟨(R Z401 u68 68),Z5340,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1466,(R Z6372 u82 82),Z1466,Z1466⟩,⟨Z2329,(R Z6961 u98 98),Z2329,Z2329⟩,⟨Z3528,(R Z7437 u89 89),Z3528,Z3528⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5603,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),(R Z6544 u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2473 112),(R Z7071 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3829,(R (R Z7524 u82 82) u98 98),Z3829,Z3829⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5857,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1948 u54 54),(R Z6741 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2958,Z7143,Z2958,Z2958⟩,⟨Z4860,(R (R Z7620 u116 116) u122 122),Z4860,Z4860⟩⟩⟩,⟨⟨⟨Z247,Z5152,(R Z7744 u98 98),Z247⟩,⟨(R u96 Z1238 96),(R Z6158 u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u122 122),(R Z6855 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5378,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1508,Z6416,Z1508,Z1508⟩,⟨(R u48 Z2350 48),(R Z6983 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3608,(R Z7455 u116 116),Z3608,Z3608⟩⟩,⟨⟨Z671,Z5652,Z671,Z671⟩,⟨(R u96 Z1654 96),Z6594,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,(R (R Z7089 u82 82) u116 116),Z2647,Z2647⟩,⟨Z3864,(R (R Z7549 u82 82) u122 122),Z3864,Z3864⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),(R Z5960 u68 68),(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z2004,(R (R Z6779 u68 68) u82 82),Z2004,Z2004⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7162 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4927,(R Z7645 u98 98),Z4927,Z4927⟩⟩⟩,⟨⟨⟨Z294,Z5217,(R Z7773 u122 122),Z294⟩,⟨(R (R Z1354 u82 82) u89 89),Z6206,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u75 Z2230 75),(R Z6887 u82 82),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3397,(R (R Z7401 u82 82) u98 98),Z3397,Z3397⟩⟩,⟨⟨Z510,Z5416,Z510,Z510⟩,⟨(R u32 Z1535 32),Z6464,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),Z7005,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3654,(R Z7483 u122 122),Z3654,Z3654⟩⟩,⟨⟨Z718,Z5736,Z718,Z718⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6652,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2774 118),(R Z7107 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z4737,(R (R Z7578 u89 89) u98 98),Z4737,Z4737⟩⟩,⟨⟨Z1095,(R (R Z6006 u68 68) u116 116),Z1095,Z1095⟩,⟨Z2026,(R (R Z6798 u68 68) u82 82),Z2026,Z2026⟩,⟨(R Z3101 u122 122),(R Z7199 u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩,⟨Z5017,(R Z7664 u122 122),Z5017,Z5017⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5269,(R (R Z7805 u116 116) u122 122),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z6318,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),Z6933,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3455,Z7419,Z3455,Z3455⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5560,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1580 32),(R Z6508 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),(R Z7039 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3706,(R Z7505 u82 82),Z3706,Z3706⟩⟩,⟨⟨Z774,Z5778,Z774,Z774⟩,⟨(R (R Z1869 u68 68) u116 116),(R (R Z6721 u68 68) u98 98),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u53 Z2802 53),(R (R Z7125 u89 89) u122 122),(R u53 Z2802 53),(R u53 Z2802 53)⟩,⟨Z4785,Z7598,Z4785,Z4785⟩⟩,⟨⟨Z1177,(R Z6058 u89 89),Z1177,Z1177⟩,⟨(R u112 Z2065 112),(R Z6817 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3147,(R Z7221 u116 116),Z3147,Z3147⟩,⟨Z5068,(R (R Z7689 u89 89) u98 98),Z5068,Z5068⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27273 ok27273)
