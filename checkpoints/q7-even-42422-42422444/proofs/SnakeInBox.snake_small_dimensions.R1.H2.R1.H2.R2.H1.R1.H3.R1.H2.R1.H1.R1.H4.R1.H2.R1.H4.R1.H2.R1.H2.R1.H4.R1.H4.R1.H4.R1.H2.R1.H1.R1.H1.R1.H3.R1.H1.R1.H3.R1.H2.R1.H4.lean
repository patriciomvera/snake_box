import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34811 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3539325) (lf 8560235096289913225252) (lf 1138821)) (node (lf 3892690988) (lf 9298077839840896450600) (lf 3892690988) (lf 3892690988)) (node (lf 100949364644900102929432590) (lf 945844441829752844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1126008766681628680) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3154370575) (lf 9372080975723843518480) (lf 3154370575) (lf 3154370575)) (node (lf 133053390684306) (lf 9372080991117006307372) (lf 133053390684306) (lf 133053390684306)) (node (lf 16443416787) (lf 127554154201110) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618513076) (lf 9076689873965052117004) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1253401) (lf 6715398554930970476572) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 8855355991966666555450) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 1098969579348983846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372076526007534436538) (lf 1044916484389912596) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664369572614550765582) (lf 8043600158137004769310) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15369674885) (lf 9150666042126304673878) (lf 15369674885) (lf 15369674885)) (node (lf 1056857) (lf 666610811518697480) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 1107996566926999574) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581647) (lf 6346382602065745772560) (lf 8781596026274342125606) (lf 581647)) (node (lf 103365905588364) (lf 7527055302971760164908) (lf 103365905588364) (lf 103365905588364)) (node (lf 8191291231262545068174) (lf 1157516373229092878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374734) (lf 1099009158747635720) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 44533509398537) (lf 9297915701458217795608) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 9371864819434403758126) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1157533966220705818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 9076464695083194810382) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 31887850700827) (lf 9150422815860589019164) (lf 31887850700827) (lf 31887850700827)) (node (lf 8523341883) (lf 9298276008120105762874) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 945866983227408458) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243663455) (lf 7453376399873705295892) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 29140078370853) (lf 7822338308443889827870) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321030) (lf 88520216551438) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1712289) (lf 891794094777597960) (lf 1712289) (lf 1712289)) (node (lf 3522875) (lf 1126035154961088534) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155085) (lf 8855148803294062952464) (lf 9224317901636362715206) (lf 1155085)) (node (lf 855780697969049742) (lf 8855274919476792344620) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 141297176461332) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 747674506507763724) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1728659) (lf 9371927857734559154200) (lf 1728659) (lf 1728659)) (node (lf 8120639529) (lf 9372080992216517935150) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 747687700647411745) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 8781343811501069385742) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618172539944263818) (lf 9298140883638609985564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 8855365009061525962828) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1157560358258262098) (lf 16980353243) (lf 16980353243)) (node (lf 9445881518900173848766) (lf 1044919782924828694) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1026919682631049348) (lf 9150566932148176764958) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6040436811) (lf 91270269943816) (lf 6040436811) (lf 6040436811)) (node (lf 66527500509225) (lf 738675003700232200) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 7453376403172240179226) (lf 3424599) (lf 3424599)))) (node (node (node (lf 95118293082253) (lf 8043699229632225706000) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 9150539918246993887276) (lf 16174686383) (lf 16174686383)) (node (lf 1089988771796639890) (lf 1157559254585868308) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329169461) (lf 7748371178268217606156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136316053) (lf 7822131141761518780444) (lf 117110136316053) (lf 117110136316053)) (node (lf 8254906427) (lf 9298077847537477845046) (lf 8254906427) (lf 8254906427)) (node (lf 14564270233) (lf 1098968477689872420) (lf 14564270233) (lf 14564270233)) (node (lf 69277487677498) (lf 7453376396575170412558) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 121508719730843) (lf 8855211861385427648542) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515697) (lf 9371927887421373104206) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 1157560360539963508) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 945847186716147734) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999369) (lf 7600842277067709333544) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436448843) (lf 141304022384648) (lf 5436448843) (lf 5436448843)) (node (lf 1117024664621220008) (lf 1107975676205760520) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3482023) (lf 8781397866791225835556) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 10000375941) (lf 3441023) (lf 9224317882944665042980) (lf 10000375941)) (node (lf 1417261) (lf 8855392010868080934952) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1157555955514064908) (lf 114912858267791) (lf 114912858267791)) (node (lf 61580100878382) (lf 1098989367538040840) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 113810124955787) (lf 8043483061248158040088) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716799950966136868) (lf 7600896323561772761134) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443482325) (lf 134151224066070) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040562678857908) (lf 8560235083095773691916) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 48932092846101) (lf 6862999529118679597084) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107381) (lf 8855364999165921312826) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 1157562554328760358) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615709) (lf 6051225691885624573972) (lf 8389615709) (lf 8389615709))) (node (node (lf 8191210140627843104910) (lf 9371765731446508404766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125358554284164) (lf 9372062999808240975958) (lf 125358554284164) (lf 125358554284164)) (node (lf 1827033) (lf 747675606019325960) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 1098993765584617494) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1677860873) (lf 7526974222785304559632) (lf 8781695105466144456742) (lf 1677860873)) (node (lf 7449485359) (lf 9150368781461153497132) (lf 7449485359) (lf 7449485359)) (node (lf 5436465169) (lf 1157536164438687758) (lf 5436465169) (lf 5436465169)) (node (lf 1144045712696787118) (lf 1126035154961088520) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 82209907429036952849055752) (lf 7896026202248525037592) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437260579666835849238) (lf 9298086850338686091310) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804250415303) (lf 945844442769276954) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371822294) (lf 891790796242731022) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102814874558611) (lf 8043681221830785957916) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 9150503904843137646664) (lf 4228243487) (lf 4228243487)) (node (lf 9224362949183415074970) (lf 1071967772794011722) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457138711704186634747998) (lf 9224263830953043476500) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3490021413) (lf 9298077834343338311710) (lf 3490021413) (lf 3490021413)) (node (lf 14564270279) (lf 141303216980001) (lf 14564270279) (lf 14564270279)) (node (lf 1990891) (lf 1107966880112607240) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 7748371185964799000602) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217805837) (lf 6862963493724590800912) (lf 9003083073541012045894) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 7896107278036934131756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1157516373631746068) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1044912086343401484) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 9298275989428408090648) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 8855355988668131672116) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1157533966891794468) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554777) (lf 7453223274187839537166) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944730714125) (lf 9372062967922403770396) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056831) (lf 9371900864724097204300) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 1157559260223012968) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 1125984577425457174) (lf 1056889) (lf 1056889))) (node (node (lf 29689901285415) (lf 9298239963929923944478) (lf 29689901285415) (lf 29689901285415)) (node (lf 129207314784459) (lf 141300800765960) (lf 129207314784459) (lf 129207314784459)) (node (lf 65977744687144) (lf 945840589646282760) (lf 65977744687144) (lf 65977744687144)) (node (lf 3473755) (lf 9002902905366661087258) (lf 3473755) (lf 3473755)))) (node (node (node (lf 112711552966797) (lf 8855364976076177129488) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 9150548925446248644652) (lf 11879653521) (lf 11879653521)) (node (lf 64327403610195) (lf 88521021014038) (lf 64327403610195) (lf 64327403610195)) (node (lf 68177573347380) (lf 7305658327697637818380) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 117110136283269) (lf 9150296715071022415900) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107355) (lf 9371900852629469298742) (lf 12685107355) (lf 12685107355)) (node (lf 51133398212635) (lf 1157562554194542628) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067163835) (lf 8560235084195285319694) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1302559) (lf 6715398556030482104350) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 9298276019115222040654) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 1157562559697469558) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 1125991174495322134) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335525) (lf 7896026211044618059816) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832738507) (lf 1157506477490077708) (lf 14832738507) (lf 14832738507)) (node (lf 137454927306954) (lf 945847186716147720) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408249) (lf 7453376408669798318116) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1220741) (lf 5756068777307456864272) (lf 9076870031144286797860) (lf 1220741)) (node (lf 499757) (lf 9371927866530652176424) (lf 499757) (lf 499757)) (node (lf 113813078204559) (lf 1157506477624295438) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090799) (lf 1071972167417741320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 927837190414786698) (lf 6862900447727854010392) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16443187381) (lf 9371783754641110941742) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 141304022384662) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 9224317869750525509644) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454292) (lf 9371765730346996776988) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685058221) (lf 9298122885732774887482) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 1157552660871446598) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658288700) (lf 7453223277486374420500) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270365) (lf 7822257243650597011486) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 9372026973210245202010) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 1044913185854963720) (lf 1810649) (lf 1810649)) (node (lf 3522857) (lf 1099005860212703254) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 8043483056850111528976) (lf 7748542346939895201862) (lf 40134926082057)) (node (lf 7449468943) (lf 8855247897879028072492) (lf 7449468943) (lf 7449468943)) (node (lf 5436416017) (lf 1157555955648282638) (lf 5436416017) (lf 5436416017)) (node (lf 7584210993) (lf 8559928838321111941132) (lf 7584210993) (lf 7584210993))) (node (node (lf 7674638256168252850316) (lf 8043618169236979400728) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388711) (lf 8855419035764380090414) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061571270) (lf 1071945232335880218) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1071934784021905422) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 9298077833243826683932) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 9371873840927309676616) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 1157562556744679498) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711701987074490430) (lf 9224416953340374351892) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125906229469349) (lf 9298086841542593069086) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077641) (lf 88520081375240) (lf 15638077641) (lf 15638077641)) (node (lf 15638241445) (lf 108856348950536) (lf 15638241445) (lf 15638241445)) (node (lf 3424585) (lf 9224110711864247484442) (lf 3424585) (lf 3424585)))) (node (node (node (lf 86321394720907) (lf 9297933711458680799248) (lf 9224416983027188301898) (lf 86321394720907)) (node (lf 7583703087) (lf 8043699245025388494892) (lf 7583703087) (lf 7583703087)) (node (lf 6040485971) (lf 1157536164841340948) (lf 6040485971) (lf 6040485971)) (node (lf 2023667) (lf 6051225687487578062860) (lf 2023667) (lf 2023667))) (node (node (lf 46182978256917) (lf 6346391615862070296604) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416524441) (lf 9150666023434607001652) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1157540563961659428) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302006923448) (lf 9002749776382260445198) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237069837) (lf 7895963155152276619294) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 9150566957436944203852) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1157562558757945448) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 945846087204503574) (lf 2105593) (lf 2105593))) (node (node (lf 12215189671) (lf 7379472340983537303592) (lf 12215189671) (lf 12215189671)) (node (lf 120410416439435) (lf 141302814277640) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803273) (lf 1107970178647539720) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408225) (lf 8781695098869074690074) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7527046286980976582794) (lf 8043744265628499492880) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953269) (lf 9150566939844758159404) (lf 16308953269) (lf 16308953269)) (node (lf 12544200349672429731860) (lf 91270269943830) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104933028053) (lf 8781397853597086302220) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7822230218758660702340) (lf 6862945485923151052828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845856923) (lf 9150666024534118629430) (lf 16845856923) (lf 16845856923)) (node (lf 52232909905947) (lf 1157536166049300518) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791611) (lf 8781695092272004923406) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 34636696870927) (lf 8043564129339985739806) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369609417) (lf 9371927890719907987540) (lf 15369609417) (lf 15369609417)) (node (lf 14967038111) (lf 738667307118723080) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 1071965570347876374) (lf 3424537) (lf 3424537))) (node (node (lf 128105521160357) (lf 8043618178033072422952) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 1157509776025010188) (lf 1695823) (lf 1695823)) (node (lf 8389238829) (lf 1107976775717404680) (lf 8389238829) (lf 8389238829)) (node (lf 3506553) (lf 9002902910864219226148) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 319497) (lf 8043465042451602014224) (lf 9002902911963730853926) (lf 319497)) (node (lf 103915460010125) (lf 9298275998224501112872) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491847) (lf 1157509776159227918) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485263) (lf 1071984262045827080) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 9297870665461944008728) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148056213) (lf 9371846805035894243374) (lf 12148056213) (lf 12148056213)) (node (lf 65426781003847) (lf 747686059164614682) (lf 65426781003847) (lf 65426781003847)) (node (lf 65978684325942) (lf 666610811652964366) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 32437673631771) (lf 7822257242551085383708) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 9298140900131284402234) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 1107994370789785670) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606779068) (lf 7305658332095684329492) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319069) (lf 9150422816960100646942) (lf 1319069) (lf 1319069)) (node (lf 14362984647) (lf 9298276037806919712880) (lf 14362984647) (lf 14362984647)) (node (lf 1777873) (lf 1125977980355592200) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 1108016358136594454) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10403045515) (lf 6346391609265000529936) (lf 9076707920249398837318) (lf 10403045515)) (node (lf 131403519221927) (lf 9371765739143089799212) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948559) (lf 1157560353694859278) (lf 16174948559) (lf 16174948559)) (node (lf 132506789224625) (lf 6051198665889813790732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220755) (lf 9298086838244058185752) (lf 1220755) (lf 1220755)) (node (lf 8120639543) (lf 9298239972726016966702) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101254) (lf 1107974029354909722) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440295513) (lf 6125012664882062114830) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120409073868939) (lf 9371900838335818137628) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819292319) (lf 9372026963314640552008) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 1071972170840522834) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 747682203089190934) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 810742502202318980) (lf 8855401012569777553438) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 50033081294923) (lf 141297176444936) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 130849265860616) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 8560036932408750424090) (lf 3539279) (lf 3539279)))) (node (node (node (lf 112710479093899) (lf 7600896307069098344464) (lf 9076843034835289964626) (lf 112710479093899)) (node (lf 7583703057) (lf 9371864818334892130348) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 1157552657516003348) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 8781343810401557757964) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 6862900449926877265948) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094124059) (lf 8043618185729653817398) (lf 4094124059) (lf 4094124059)) (node (lf 14564368585) (lf 1071946882073083940) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979451) (lf 7748380186566983991310) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736230924) (lf 7527046288075924013086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 9372026965513663807564) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 1108016361022341230) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 1107975676205760534) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 8855211866882985787432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228362) (lf 141303619682312) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1117024664621449416) (lf 945846087204503560) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2080514063) (lf 9371927853336512643088) (lf 2080514063) (lf 2080514063)) (node (lf 12550856851) (lf 9298239971626505338924) (lf 12550856851) (lf 12550856851)) (node (lf 134704738771155) (lf 111061479538710) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 7748524300655548481548) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650343447) (lf 8043555121041219354652) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 8043681238323460374586) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 1157552658723962918) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501134010) (lf 738671705165316116) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52228882882575) (lf 6862999530218191224862) (lf 52228882882575) (lf 52228882882575)) (node (lf 15369576581) (lf 9372081013107238862932) (lf 15369576581) (lf 15369576581)) (node (lf 778329) (lf 1044912086343319560) (lf 778329) (lf 778329)) (node (lf 3375389) (lf 945866977925742614) (lf 3375389) (lf 3375389))) (node (node (lf 1044936279962468516) (lf 7600959370658021179432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028197556295) (lf 747686058225090572) (lf 61028197556295) (lf 61028197556295)) (node (lf 8322121772) (lf 1044943972181000200) (lf 8322121772) (lf 8322121772)) (node (lf 3416479) (lf 8781559996377811468324) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 8781596025174830497828) (lf 1204357)) (node (lf 376876) (lf 9371864816135868874792) (lf 376876) (lf 376876)) (node (lf 114912858300615) (lf 1157540562351046668) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438094895) (lf 945866977925742600) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 5829873772398985314328) (lf 43433863667727) (lf 43433863667727)) (node (lf 133053390700690) (lf 7822230230848925761582) (lf 133053390700690) (lf 133053390700690)) (node (lf 14295916693) (lf 141302814277654) (lf 14295916693) (lf 14295916693)) (node (lf 9298276040563618382004) (lf 9224263826554996965388) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 13745439023113) (lf 6862972507520915324956) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 9298077849736501100602) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 1157559255793827878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 1071938082556788756) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 8855256897381701435422) (lf 122606218076303) (lf 122606218076303)) (node (lf 125358554317000) (lf 9298239994716249522262) (lf 125358554317000) (lf 125358554317000)) (node (lf 729121) (lf 78066802081800) (lf 729121) (lf 729121)) (node (lf 3522845) (lf 1126010965704917014) (lf 3522845) (lf 3522845)))) (node (node (node (lf 319511) (lf 6641530507245635469328) (lf 9002956955159259398182) (lf 319511)) (node (lf 103365704188044) (lf 7600842279266732589100) (lf 103365704188044) (lf 103365704188044)) (node (lf 8781650092566125297806) (lf 891801246435426318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374702) (lf 1108016358136594440) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 82209907356971112272592904) (lf 7527046284777389129752) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9002857885867424645268) (lf 8043708253324154880046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215052822) (lf 909815645750247450) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421719) (lf 693632409685639182) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 49481915793435) (lf 9297996768450533867548) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228309039) (lf 9372062984415078187066) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 1157540566511796298) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243663423) (lf 8560181044298291658772) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 28590255439909) (lf 8043699237328807100446) (lf 28590255439909) (lf 28590255439909)) (node (lf 12101460473106039095304) (lf 88520619204628) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9445732885817342951584) (lf 909808493555515400) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 6125057707475405668378) (lf 3375425) (lf 3375425)))) (node (node (node (lf 24740957921293) (lf 9297870661063897497616) (lf 8781695123058330501190) (lf 24740957921293)) (node (lf 1071961176731410598) (lf 9297996777246626889772) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948553) (lf 725164212334313492) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011328954544) (lf 891789696731103244) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1220629) (lf 9150666008041444212760) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 9371765743541136310324) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 747687708901818404) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 9002704740385986658318) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618171440365453450) (lf 9371927859933582409756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516157) (lf 9150512914241415659596) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 1157562557281550418) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 1071941381091704854) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 9298140884738121613342) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 108862456250376) (lf 120410416455883) (lf 120410416455883)) (node (lf 65978214719560) (lf 747682203089190920) (lf 65978214719560) (lf 65978214719560)) (node (lf 3539287) (lf 7748524308352129875994) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112710479126669) (lf 9298077826646756917264) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 9298113870836938735660) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970819895442) (lf 1107974028952256532) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 68177774944340) (lf 8560027917512914272268) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 99516339626117) (lf 7895918118056491204636) (lf 99516339626117) (lf 99516339626117)) (node (lf 67624193450011) (lf 9371864823832450269238) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 1157559255659610148) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140467) (lf 7748524301755060109326) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8117414157133615939732) (lf 9150359766565317345310) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515681) (lf 9150666037728258162766) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 1126034058066739316) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 1044926379994693654) (lf 3408145) (lf 3408145))) (node (node (lf 89464347826477860678582280) (lf 8855220874082240544808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6241755211) (lf 639588115115261964) (lf 6241755211) (lf 6241755211)) (node (lf 16846282987) (lf 1125990074983677960) (lf 16846282987) (lf 16846282987)) (node (lf 3506545) (lf 9002758795676143108132) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 11074117765) (lf 3473791) (lf 8781695104366632828964) (lf 11074117765)) (node (lf 401453) (lf 8855401018067335692328) (lf 401453) (lf 401453)) (node (lf 131405666967695) (lf 1157559254048997388) (lf 131405666967695) (lf 131405666967695)) (node (lf 69276682272814) (lf 1107996566926999560) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 113811198697611) (lf 9371648634557661675544) (lf 113811198697611) (lf 113811198697611)) (node (lf 11363716799950966136852) (lf 8043618181331607306286) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14832803989) (lf 141303619682326) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 8781596011980690964492) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 8043591149838238384156) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 9371873833230728282170) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139083) (lf 1157536168196784198) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615677) (lf 6125012668180596998164) (lf 8389615677) (lf 8389615677))) (node (node (lf 999903581619609742) (lf 7379535385880762466334) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125358554316932) (lf 9372081014206750490710) (lf 125358554316932) (lf 125358554316932)) (node (lf 1827025) (lf 891790796242665480) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 1108000964973576214) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666230281) (lf 7600761199080276983824) (lf 9003056034351061729318) (lf 22541666230281)) (node (lf 3154436111) (lf 9297942734051098345516) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 1157540562485264398) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 6051171644292049518604) (lf 1974385) (lf 1974385))) (node (node (lf 97316511015053) (lf 8855256894083166552088) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512784544570728470) (lf 9371873826633658515502) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 122609976631495) (lf 1157540563290570778) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822262) (lf 909805195020648462) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407060603027) (lf 9371846795140289593372) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341871) (lf 9298077857433082495048) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956382669815962) (lf 1157555959674814538) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138711704186634747966) (lf 8560199058696801173524) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413531813) (lf 9371864810638310735902) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 141303753916449) (lf 15638012103) (lf 15638012103)) (node (lf 16242262244) (lf 84664140349448) (lf 16242262244) (lf 16242262244)) (node (lf 3506497) (lf 8560027925209495666714) (lf 3506497) (lf 3506497)))) (node (node (node (lf 24191134990349) (lf 7527046280379342618640) (lf 9076870049835984470086) (lf 24191134990349)) (node (lf 1071961176664227982) (lf 9371846803936382615596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 891801246838079508) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007283) (lf 1098955282677153804) (lf 2007283) (lf 2007283))) (node (node (lf 46732801187861) (lf 9372062965723380514840) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 9371864822732938641460) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157536165915082788) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 7748371179367729233934) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025429) (lf 9372080982320913285148) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 8855401037858544992332) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 1108013062487457896) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 747687700647411734) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 9372026940224896368670) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221707) (lf 115459526115336) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789388489) (lf 1044919782924828680) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490139) (lf 9224263834251578359834) (lf 3490139) (lf 3490139)))) (node (node (node (lf 6346382602072256233604) (lf 9298086833846011674640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686377) (lf 9298122878036193493036) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369429) (lf 141297579147286) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576213) (lf 7453232280287582666764) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6641530511650192507012) (lf 9297870667660967264284) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16845873339) (lf 8855401025763917086774) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978075) (lf 891803996489564198) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067032763) (lf 9002956941965119864846) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17044242358287) (lf 6862972508620426952734) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 9372062995410194464846) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 639588113840177160) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 909835981346619414) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402149) (lf 8855256902879259574312) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980237) (lf 88520081457164) (lf 13758980237) (lf 13758980237)) (node (lf 8389533773) (lf 1044926379994693640) (lf 8389533773) (lf 8389533773)) (node (lf 3424633) (lf 7748524313849688014884) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1351813) (lf 6346364587667236257808) (lf 7748524314949199642662) (lf 1351813)) (node (lf 368653) (lf 9150666016837537234984) (lf 368653) (lf 368653)) (node (lf 131406606491851) (lf 88520215674894) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735759) (lf 1098993765584617480) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354318991) (lf 7895918115857467949080) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058213) (lf 7600959373956556062766) (lf 12685058213) (lf 12685058213)) (node (lf 65426915254355) (lf 738678859909857306) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975031351) (lf 8781695091172493295628) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118759605141657) (lf 7379535384781250838556) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058205) (lf 9371909862027747311674) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 1071965573770756166) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067245789) (lf 7748371182666264117268) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270361) (lf 7896044219945569435678) (lf 270361) (lf 270361)) (node (lf 117661570236615) (lf 9298276025712291807322) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 1071934784021839880) (lf 1810641) (lf 1810641)) (node (lf 3359023) (lf 1108013059601661974) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597722763) (lf 8855139796094808195088) (lf 8560199086184591867974) (lf 9597722763)) (node (lf 61026049777679) (lf 9371756731943835041836) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 1098966829294845966) (lf 7583965201) (lf 7583965201)) (node (lf 7584161873) (lf 8781289767206029213708) (lf 7584161873) (lf 7584161873))) (node (node (lf 936845490254913678) (lf 9150503878454858579992) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1107989974287311014) (lf 9298140893534214635566) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917878962176198) (lf 1157555956453589018) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 66528440393833) (lf 1098956382188781582) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407194820755) (lf 9371864809538799108124) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 8855401035659521736776) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 1044950573076250706) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889967) (lf 9003083046053221351444) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 99517413499013) (lf 9371873817837565493278) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143177) (lf 141296639508488) (lf 15638143177) (lf 15638143177)) (node (lf 2007269) (lf 111055640641544) (lf 2007269) (lf 2007269)) (node (lf 3457353) (lf 7305658335394219212826) (lf 3457353) (lf 3457353)))) (node (node (node (lf 95117487743115) (lf 9371720687753653223440) (lf 9224471026222716846154) (lf 95117487743115)) (node (lf 3288702993) (lf 8855355984270085161004) (lf 3288702993) (lf 3288702993)) (node (lf 6040502355) (lf 945837291111456788) (lf 6040502355) (lf 6040502355)) (node (lf 16846315731) (lf 6125012663782550487052) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516339626131) (lf 6420178592157042720796) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622825) (lf 9298239976024551850036) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 1044925280483049505) (lf 14564384969) (lf 14564384969)) (node (lf 9445854496202495295672) (lf 9076536752677232869390) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85835946946058649289785356) (lf 8043537107742221467678) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564849) (lf 9298140910026889052236) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1099009158747635745) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 1044925280483049494) (lf 2105585) (lf 2105585))) (node (node (lf 12215238823) (lf 7527046293573482151976) (lf 12215238823) (lf 12215238823)) (node (lf 129207314768011) (lf 130852689133576) (lf 129207314768011) (lf 129207314768011)) (node (lf 136905372803241) (lf 747687700647411720) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440993) (lf 9003056027753991962650) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7527046286980775231620) (lf 9371909838938003128336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550840467) (lf 9298140892434703007788) (lf 12550840467) (lf 12550840467)) (node (lf 102762974726248130400632852) (lf 141298384551958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 9002758782482003574796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7822230220957683957892) (lf 8043537106642709839900) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004373065261210) (lf 9372026953419035902006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909840411) (lf 945847186716147745) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578660539) (lf 9224416950041839468558) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915343) (lf 8855220868584682405918) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758963845) (lf 9298239993616737894484) (lf 13758963845) (lf 13758963845)) (node (lf 17114587343) (lf 747674506507681800) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 1098987168514752534) (lf 3473689) (lf 3473689))) (node (node (lf 828759099802173604) (lf 9297996775047603634216) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535523139655) (lf 738667307118895116) (lf 44535523139655) (lf 44535523139655)) (node (lf 8322416716) (lf 1125991174495322120) (lf 8322416716) (lf 8322416716)) (node (lf 3539321) (lf 9076689887159191650340) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 581641) (lf 9297843639466133225488) (lf 7748542329347709157414) (lf 581641)) (node (lf 846773498580074636) (lf 9372062974519473537064) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 738678859104550926) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773485231) (lf 1099005860212703240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 26939175854093) (lf 9371657641756916432920) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443154597) (lf 7600977388355065577518) (lf 16443154597) (lf 16443154597)) (node (lf 47834326425623) (lf 1157516374034399258) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277219209270) (lf 6051198666989325418510) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 50029859676187) (lf 7896044218846057807900) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 9371927876426256826426) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 1157560357452955718) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 7748380189865518874644) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319065) (lf 9297996769550045495326) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 81365337014280) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 1126030756914511894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 6862900443329807499280) (lf 9224281872839343685702) (lf 13624270987)) (node (lf 105015105872015) (lf 7527109346167288709164) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 1125988427059118094) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804368) (lf 6124985642184786214924) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161191059) (lf 8855401009271242670104) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 9372026949020989390894) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 1157560354500165658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295481) (lf 7305604285601620901902) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6862900449933387776138) (lf 8043744272225569259548) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325175) (lf 9298276015816687157320) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1071972168693039186) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106302) (lf 891797393312530454) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1026919682631073957) (lf 9150548917749667250206) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 49483258363979) (lf 10804707336) (lf 49483258363979) (lf 49483258363979)) (node (lf 66528037642313) (lf 134148203397128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391829) (lf 8781397861293667696666) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112711552835723) (lf 8043618164838932889616) (lf 9003083080138081812562) (lf 112711552835723)) (node (lf 11879702701) (lf 8855364991469339918380) (lf 11879702701) (lf 11879702701)) (node (lf 120410953375891) (lf 1071945231933227028) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 9002704739286475030540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99516339658901) (lf 7379409283991684235292) (lf 99516339658901) (lf 99516339658901)) (node (lf 8254890043) (lf 8855337975369133785142) (lf 8254890043) (lf 8254890043)) (node (lf 16711885013) (lf 1157555957124677668) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 8560036925811680657422) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86322065875085) (lf 7600833264370896437278) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548465) (lf 9298276018015710412876) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 1157560360137310318) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 1125990074983677974) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241161) (lf 9150359772062875484200) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995018) (lf 135250735710216) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1117024664621449384) (lf 1044925280483049480) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3539297) (lf 7453232293481722200100) (lf 3539297) (lf 3539297)))) (node (node (node (lf 25840603766799) (lf 9150666003643397701648) (lf 25840603766799) (lf 25840603766799)) (node (lf 102266796671122) (lf 9372026947921477763116) (lf 102266796671122) (lf 102266796671122)) (node (lf 14832804051) (lf 141300800765974) (lf 14832804051) (lf 14832804051)) (node (lf 139104664330421) (lf 8560181039900245147660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836387863) (lf 8855211860285916020764) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 9298059835337991585850) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 1071947981584711718) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501002938) (lf 747678904554274836) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52231030431767) (lf 8043591150937750011934) (lf 52231030431767) (lf 52231030431767)) (node (lf 15369674957) (lf 8855419057754612645974) (lf 15369674957) (lf 15369674957)) (node (lf 778321) (lf 1071933684510195720) (lf 778321) (lf 778321)) (node (lf 3391773) (lf 1044946171204288534) (lf 3391773) (lf 3391773))) (node (node (lf 1044936280432255142) (lf 7896107275837910876200) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 43435743043599) (lf 1157516373094875148) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 1071965570347876360) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 9002920925262728740900) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1204363) (lf 3383707) (lf 9002956954059747770404) (lf 1204363)) (node (lf 475180) (lf 8855364989270316662824) (lf 475180) (lf 475180)) (node (lf 114912858300559) (lf 1157552656979132428) (lf 114912858300559) (lf 114912858300559)) (node (lf 69276749652046) (lf 1044946171204288520) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 113810124972175) (lf 6346382606463792283672) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 9297969756748374245422) (lf 1482805) (lf 1482805)) (node (lf 16443449557) (lf 130852689133590) (lf 16443449557) (lf 16443449557)) (node (lf 9150688575524852891828) (lf 7748542315054057996300) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 48929945346069) (lf 8043564128240474112028) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 9371864826031473524794) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 1157560355305472038) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615733) (lf 1107966880112623636) (lf 8389615733) (lf 8389615733))) (node (node (lf 999887088878043278) (lf 9150404802561591132190) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 116561924391044) (lf 9372026971011221946454) (lf 116561924391044) (lf 116561924391044)) (node (lf 106390194915959185433296928) (lf 693632409685573640) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359007) (lf 1044950569250865174) (lf 3359007) (lf 3359007)))) (node (node (node (lf 581655) (lf 6715317483540607893520) (lf 9076743931454231822374) (lf 581655)) (node (lf 846773498580074636) (lf 8043564137036567134252) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125265038) (lf 1157533965415399438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913600174) (lf 1108019656671526920) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 82209907429036952849072140) (lf 9371720692151699734552) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 8855364992568851546158) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1157536165243994138) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 738668406630432782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 49481915809819) (lf 9371783744745506291740) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228309023) (lf 9372080998813587701818) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1044946175029739594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69826975227999) (lf 8781541973183208931348) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2953117733) (lf 8855355976573503766558) (lf 2953117733) (lf 2953117733)) (node (lf 12101532535098593320968) (lf 88521021857818) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1925349) (lf 945837291111350280) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 7305649328194964455450) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42333143965709) (lf 9371657637358869921808) (lf 9003056051943247773766) (lf 42333143965709)) (node (lf 1071953480082833550) (lf 9371783753541599313964) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027399313) (lf 1157509776561881108) (lf 14027399313) (lf 14027399313)) (node (lf 16577896691) (lf 909804095509020684) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 9298239960631389061144) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 8043618184630142189620) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 747687706754334756) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955257345633878072) (lf 6125057700878335901710) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8043618172539877081226) (lf 9150666010240467468316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516153) (lf 9298086866831360507980) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 1071984265468428392) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 1098962979258581014) (lf 1056895) (lf 1056895))) (node (node (lf 30239724216359) (lf 9371927861033094037534) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 141300532297736) (lf 129206509478091) (lf 129206509478091)) (node (lf 65978214719528) (lf 891797393312530440) (lf 65978214719528) (lf 65978214719528)) (node (lf 3359067) (lf 8560181047596826542106) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112711552868493) (lf 9371864802941729341456) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9371900847131911159852) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954113170) (lf 1157560354097512468) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68177774944308) (lf 8781388846397831544844) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 117108525670533) (lf 8043492070646436053020) (lf 117108525670533) (lf 117108525670533)) (node (lf 8254873627) (lf 8043708257722201391158) (lf 8254873627) (lf 8254873627)) (node (lf 1794139) (lf 1157560355171254308) (lf 1794139) (lf 1794139)) (node (lf 140204713140459) (lf 9002902898769591320590) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8117414157133615939724) (lf 9297933719155262193694) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105529) (lf 9298239990318203011150) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 1157562559563251828) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 1071947978161569814) (lf 3440913) (lf 3440913))) (node (node (lf 89464347826477860678565896) (lf 9150368779262130241576) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5167996941) (lf 1157503178955145228) (lf 5167996941) (lf 5167996941)) (node (lf 16040943819) (lf 891803990382395400) (lf 16040943819) (lf 16040943819)) (node (lf 3539313) (lf 9076545771971115532324) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1155205) (lf 3506559) (lf 9003056033251550101540) (lf 1155205)) (node (lf 3020201997) (lf 9150548923247225389096) (lf 3020201997) (lf 3020201997)) (node (lf 122609439695047) (lf 1157560353560641548) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735787) (lf 1126010965704917000) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 783713206245908618) (lf 6198817661073102192664) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593222676) (lf 8855274920576303972398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443416725) (lf 141303753916438) (lf 16443416725) (lf 16443416725)) (node (lf 69827109511255) (lf 9002956940865608237068) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210760) (lf 6863008536317934354460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 8043735281518988918842) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139035) (lf 945864784204152902) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389566557) (lf 8559982885914686996500) (lf 8389566557) (lf 8389566557))) (node (node (lf 1318945) (lf 7527109338470707314718) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9150666044325327929434) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 909805195020582920) (lf 2105567) (lf 2105567)) (node (lf 3457321) (lf 1126015363751493654) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133852274697) (lf 7822122127965194256400) (lf 9076843010646034153510) (lf 40133852274697)) (node (lf 7449468967) (lf 9371729710346070769708) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 1157552657113350158) (lf 5436448785) (lf 5436448785)) (node (lf 7584211049) (lf 6124958620587021942796) (lf 7584211049) (lf 7584211049))) (node (node (lf 114908697059469) (lf 9150404799263056248856) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639143) (lf 9150539919346505515054) (lf 12416639143) (lf 12416639143)) (node (lf 135804116164807) (lf 1044923634571608090) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516011702) (lf 945833992576483342) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102814874558603) (lf 8043699236229295472668) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341855) (lf 8855365006862502707272) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 1157559258209747018) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 9224281845351552991252) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552453) (lf 8043708244528061857822) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 141304022384673) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 90162369576968) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 8781388854094412939290) (lf 3522881) (lf 3522881)))) (node (node (node (lf 41784394776589) (lf 7895981161854204739600) (lf 9224471024023693590598) (lf 41784394776589)) (node (lf 1450033) (lf 7600977387255553949740) (lf 1450033) (lf 1450033)) (node (lf 49483795300435) (lf 1157533965818052628) (lf 49483795300435) (lf 49483795300435)) (node (lf 16846348531) (lf 1107962482066112524) (lf 16846348531) (lf 16846348531))) (node (node (lf 28589181566997) (lf 9372080980121890029592) (lf 28589181566997) (lf 28589181566997)) (node (lf 12416622745) (lf 8855364995867386429492) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 945846087204503585) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360920) (lf 8560027918612425900046) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51129237069845) (lf 6715371534432717832222) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 9150548943038434689100) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1157560359734657128) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 891802890870751254) (lf 2105599) (lf 2105599))) (node (node (lf 100067236446375) (lf 9298275992726942973982) (lf 100067236446375) (lf 100067236446375)) (node (lf 129206375243915) (lf 141301337702408) (lf 129206375243915) (lf 129206375243915)) (node (lf 132506789388457) (lf 1071941381091704840) (lf 132506789388457) (lf 132506789388457)) (node (lf 3539291) (lf 9002956948562189631514) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7526974222789667537028) (lf 9298113855443775946768) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856885) (lf 9371909854331165917228) (lf 12550856885) (lf 12550856885)) (node (lf 64327672045651) (lf 90170758299670) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 7748380185467472363532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822122132367603810436) (lf 9371657643955939688476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819325083) (lf 9150548930943806783542) (lf 12819325083) (lf 12819325083)) (node (lf 52232909905995) (lf 1157533967026012198) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578857179) (lf 9076743918260092289038) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 34636696870935) (lf 7600842271570151194654) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 9372081009808703979598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 666609712007053320) (lf 14967038159) (lf 14967038159)) (node (lf 3375385) (lf 945864778902454294) (lf 3375385) (lf 3375385))) (node (node (lf 128104984289447) (lf 9150404808059149271080) (lf 128104984289447) (lf 128104984289447)) (node (lf 14832738445) (lf 141296639590412) (lf 14832738445) (lf 14832738445)) (node (lf 8389533741) (lf 1071947978161569800) (lf 8389533741) (lf 8389533741)) (node (lf 3449251) (lf 8560181053094384680996) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 122889) (lf 7600743184681767469072) (lf 8560181054193896308774) (lf 122889)) (node (lf 3020201997) (lf 9298239969427482083368) (lf 3020201997) (lf 3020201997)) (node (lf 122609439694991) (lf 141296773808142) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735727) (lf 1108000964973576200) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354310794) (lf 8043492068447412797464) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058197) (lf 8855337970971087274030) (lf 12685058197) (lf 12685058197)) (node (lf 48934106587159) (lf 1157515274522755098) (lf 48934106587159) (lf 48934106587159)) (node (lf 69277286588502) (lf 9003083041655174840332) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 972878685320454292) (lf 7527109337371195686940) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091061) (lf 8855419042361449857082) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 1157555959406379078) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067245757) (lf 8560027921910960783380) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270353) (lf 8043618172535514284062) (lf 270353) (lf 270353)) (node (lf 13826064583) (lf 9372063002007264231514) (lf 13826064583) (lf 13826064583)) (node (lf 2105565) (lf 1098956382188716040) (lf 2105565) (lf 2105565)) (node (lf 3391797) (lf 1126027458379579414) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10403029131) (lf 9297861653864642740240) (lf 8781560015069509140550) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 7527091331768779194412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 1157559254183215118) (lf 14027448525) (lf 14027448525)) (node (lf 7584161841) (lf 9002650696090946486284) (lf 7584161841) (lf 7584161841))) (node (node (lf 936845490254913676) (lf 9371864807339775852568) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3825655861) (lf 9371927869829187059758) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101266) (lf 1098966830100152346) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528440393817) (lf 1107963581577740302) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073901723) (lf 8043708243428550230044) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 9150548940839411433544) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 1157552661676752978) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824415) (lf 9076870022348193775636) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229502117) (lf 8043735266125826129950) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874766045382) (lf 88520215609352) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16443547813) (lf 115454224023560) (lf 16443547813) (lf 16443547813)) (node (lf 3539273) (lf 7453232287984164061210) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112709673787531) (lf 9371765723749927010320) (lf 9224480033421971603530) (lf 112709673787531)) (node (lf 3288670225) (lf 9150503889449974857772) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 1157540562887917588) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056435) (lf 7748326142271943819276) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670547) (lf 6641539521041959993372) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622809) (lf 9372026952319524274228) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1044925284308811812) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 9224110705267177717774) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 6420241643651337650206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 9150666036628746534988) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 1099009161767583854) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 1071946878649925654) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 7822194198753371848744) (lf 1384489) (lf 1384489)) (node (lf 1053962173398221003) (lf 141303216979976) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132506789159081) (lf 891802890870751240) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473761) (lf 9003083049351756234778) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7527046286980976582788) (lf 8855419019271705673744) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308986037) (lf 9371927868729675431980) (lf 16308986037) (lf 16308986037)) (node (lf 12544308438262711230484) (lf 108862456250390) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905641074869) (lf 9076545758776975998988) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7822230220957885309060) (lf 6862963500321660567580) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548349) (lf 9372062982216054931510) (lf 1548349) (lf 1548349)) (node (lf 67626341195803) (lf 1157540564095877158) (lf 67626341195803) (lf 67626341195803)) (node (lf 138004481663163) (lf 9003083042754686468110) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52231030431771) (lf 9297942726354516951070) (lf 52231030431771) (lf 52231030431771)) (node (lf 15369674953) (lf 9372026969911710318676) (lf 15369674953) (lf 15369674953)) (node (lf 14966972575) (lf 891789696731021320) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 1107994367903711254) (lf 3490073) (lf 3490073))) (node (node (lf 8560118009301034123428) (lf 9371783751342576058408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028331806795) (lf 738678858970333196) (lf 61028331806795) (lf 61028331806795)) (node (lf 8322416684) (lf 909835981346619400) (lf 8322416684) (lf 8322416684)) (node (lf 3375485) (lf 7748542328248197529636) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 188431) (lf 9371630615761105649680) (lf 9224281855247157641254) (lf 188431)) (node (lf 103365905588388) (lf 9372080988917983051816) (lf 103365905588388) (lf 103365905588388)) (node (lf 131405532684431) (lf 1157515273717448718) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407411798191) (lf 1108013059601661960) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 44531361898509) (lf 6715371531134182948888) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443154581) (lf 8855355985369596788782) (lf 16443154581) (lf 16443154581)) (node (lf 65426781003799) (lf 891797393312587802) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672215) (lf 7305577264003856629774) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738724379) (lf 8043618171436002656284) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 9298239979323086733370) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 1126008769299300422) (lf 138003407855771) (lf 138003407855771)) (node (lf 2089087) (lf 8560036929110215540756) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 9371783745845017919518) (lf 1319057) (lf 1319057)) (node (lf 57729796874311) (lf 9372081028500401651824) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777825) (lf 693635708220506120) (lf 1777825) (lf 1777825)) (node (lf 3391803) (lf 1108019656671526934) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624369291) (lf 7526983229984559317008) (lf 8781596043866528170054) (lf 13624369291)) (node (lf 131404458746023) (lf 7896044227642150830124) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 1157562552718147598) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731804336) (lf 7305577262904345001996) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1269907) (lf 9150548914451132366872) (lf 1269907) (lf 1269907)) (node (lf 8120639541) (lf 9298276001523035996206) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 1125988427864424474) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 7748326143371455447054) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043492070650799079562) (lf 8855419025868775440412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 9372062992111659581512) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 1157555960211685458) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 909811792090447894) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026915284316102788) (lf 9371909846634584522782) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5235114059) (lf 17247158280) (lf 5235114059) (lf 5235114059)) (node (lf 66528037642281) (lf 135247849242632) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424597) (lf 9076545766473557393434) (lf 3424597) (lf 3424597)))) (node (node (node (lf 86321394720901) (lf 9297996761853464100880) (lf 9224480053213180903534) (lf 86321394720901)) (node (lf 11879702697) (lf 9298086849239174463532) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954121427) (lf 1157555956050935828) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727597867061) (lf 6125057699778824273932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525703317) (lf 7526983236581629083676) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624059232283) (lf 9150485880549023481910) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 1098968476816801825) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 8781397854696597929998) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 121506572230805) (lf 7822194193255813709854) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548449) (lf 9372062994310682837068) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 1126030759531855982) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 891803990382395414) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 9297933724652820332584) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173398212746) (lf 141303753916424) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1080992018976014504) (lf 1071946878649925640) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375473) (lf 7748380198661611896868) (lf 3375473) (lf 3375473)))) (node (node (node (lf 43432789811215) (lf 9372026932528314974224) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053390700724) (lf 9298276000423524368428) (lf 133053390700724) (lf 133053390700724)) (node (lf 134705007206611) (lf 115459526115350) (lf 134705007206611) (lf 134705007206611)) (node (lf 134705544077493) (lf 8781541968785162420236) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447000599) (lf 9297933718055750565916) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 9371846811632964010042) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 1157555957258895398) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034554964132026) (lf 891794094777614356) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550798358) (lf 8855247890182446678046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295867525) (lf 9298140915524447191126) (lf 14295867525) (lf 14295867525)) (node (lf 778273) (lf 1098955282677071880) (lf 778273) (lf 778273)) (node (lf 3440925) (lf 1071967769371164694) (lf 3440925) (lf 3440925))) (node (node (lf 1044936280432255140) (lf 9371846801737359360040) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 61029271330891) (lf 1157533965281181708) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826572574799) (lf 1098987168514752520) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473789) (lf 9076707901557701165092) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 9799024772) (lf 3408255) (lf 9076743930354720194596) (lf 9799024772)) (node (lf 475182) (lf 9150512894450206359592) (lf 475182) (lf 475182)) (node (lf 131405666967751) (lf 1071945231396356108) (lf 131405666967751) (lf 131405666967751)) (node (lf 69276749652014) (lf 1071967769371164680) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 113811198713999) (lf 6862891440528599253016) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987297813) (lf 7896026214343152943150) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368533) (lf 141303216979990) (lf 14564368533) (lf 14564368533)) (node (lf 9298262528114529304756) (lf 9076707888363561631756) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48929945346057) (lf 8855220867485170778140) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107741) (lf 8043708259921224646714) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 1125991177113255974) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 1125981278890541076) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 999903581619609754) (lf 9297978755151535980574) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125358017413252) (lf 9298276023513268551766) (lf 125358017413252) (lf 125358017413252)) (node (lf 1827037) (lf 738668406630367240) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 1071972167417741334) (lf 3408159) (lf 3408159)))) (node (node (node (lf 581671) (lf 6862891436130552741904) (lf 9224317884044176670758) (lf 581671)) (node (lf 1433647) (lf 8855220876281263800364) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 909815644944941070) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788145326) (lf 1126034055449444360) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 82209907429036952849072136) (lf 7895990173451506008088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 9150512897748741242926) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 945840589646340122) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 747675606019391502) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421711769747) (lf 7527172387765978988572) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341879) (lf 8855355999663247949896) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 1157552661139882058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69826975227967) (lf 9076689878363098628116) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3489988645) (lf 9150503881753393463326) (lf 3489988645) (lf 3489988645)) (node (lf 14027399367) (lf 141300800765985) (lf 14027399367) (lf 14027399367)) (node (lf 1990885) (lf 1071938082556772360) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 7453223280784909303834) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217707533) (lf 8855193839290336739344) (lf 9224416980828165046342) (lf 42334217707533)) (node (lf 1071961176731410574) (lf 7527172396562072010796) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 747686058761961492) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 945832893064855564) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 9372026936926361485336) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639145) (lf 7527172400960118521908) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 1157516374705487908) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 7305649321597894688782) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 9372026939125384740892) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 8855392030659290234956) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 1157555961688080488) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 1107970178647539734) (lf 1056893) (lf 1056893))) (node (node (lf 3154452519) (lf 9150666011339979096094) (lf 3154452519) (lf 3154452519)) (node (lf 113813212455051) (lf 111061479538696) (lf 113813212455051) (lf 113813212455051)) (node (lf 61579698176040) (lf 909811792090447880) (lf 61579698176040) (lf 61579698176040)) (node (lf 3391835) (lf 8781541976481743814682) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112711552835717) (lf 8043708236831480463376) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 8855401020266358947884) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1157562553120800788) (lf 1744981) (lf 1744981)) (node (lf 65978550091828) (lf 9002749775282748817420) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 117110136348821) (lf 8855148809891132719132) (lf 117110136348821) (lf 117110136348821)) (node (lf 11585104751533025091610) (lf 9298086854736732602422) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 51133398278219) (lf 1125990077601628196) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067163867) (lf 7748542316153569624078) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 8117414157133615890572) (lf 9371720695450234617886) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1450145) (lf 9372026966613175435342) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 1126035157578367094) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 1098969576328445974) (lf 3457297) (lf 3457297))) (node (node (lf 97318121824421) (lf 7379517376979811090472) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432139) (lf 725160913262510092) (lf 14027432139) (lf 14027432139)) (node (lf 16846250187) (lf 909818389160312840) (lf 16846250187) (lf 16846250187)) (node (lf 3375481) (lf 9224119724561060380708) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 11074183301) (lf 3539327) (lf 9003083054849314373668) (lf 11074183301)) (node (lf 368677) (lf 9298140890235679752232) (lf 368677) (lf 368677)) (node (lf 131405532717255) (lf 1157562552583929868) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192090831) (lf 1044950569250865160) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927828394321764490) (lf 6420178589958019465240) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622757) (lf 9297996778346138517550) (lf 12416622757) (lf 12416622757)) (node (lf 9003002018649834406036) (lf 137449758998550) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827109511223) (lf 9076743917160580661260) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107194376) (lf 8043600157037493141532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 8043744288718243676218) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 1157540566243360838) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389566525) (lf 7305649324896429572116) (lf 8389566525) (lf 8389566525))) (node (node (lf 270367) (lf 7600896314765679738910) (lf 270367) (lf 270367)) (node (lf 47284235075655) (lf 9298239996915272777818) (lf 47284235075655) (lf 47284235075655)) (node (lf 1826977) (lf 945833992576417800) (lf 1826977) (lf 1826977)) (node (lf 3506473) (lf 1071984262045827094) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926016521) (lf 7895909104260166680592) (lf 9003083055948826001446) (lf 40134926016521)) (node (lf 7449600047) (lf 7527082324569524437036) (lf 7449600047) (lf 7449600047)) (node (lf 7583965257) (lf 1071945231530573838) (lf 7583965257) (lf 7583965257)) (node (lf 7584211025) (lf 7748272099076415275020) (lf 7584211025) (lf 7584211025))) (node (node (lf 936836693155233932) (lf 9371765728147973521432) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12819292327) (lf 9298113871936450363438) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068487) (lf 1157552657918656538) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280234678) (lf 1044913185855029262) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120407060603019) (lf 8855355975473992138780) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 9150512912042392404040) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 1157560357721391178) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186097745982) (lf 8781695095570539806740) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125905692598437) (lf 8855364983772758523934) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906183) (lf 137449759055994) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908965) (lf 91262015422472) (lf 1908965) (lf 1908965)) (node (lf 3547567) (lf 9002749782979330211866) (lf 3547567) (lf 3547567)))) (node (node (node (lf 41784394874893) (lf 8043555114444149587984) (lf 9224480031222948347974) (lf 41784394874893)) (node (lf 3288719377) (lf 7896125292435443646508) (lf 3288719377) (lf 3288719377)) (node (lf 5772050515) (lf 909815645347594260) (lf 5772050515) (lf 5772050515)) (node (lf 16577880275) (lf 1125976880844029964) (lf 16577880275) (lf 16577880275))) (node (node (lf 46182978224149) (lf 6198817663272125448220) (lf 46182978224149) (lf 46182978224149)) (node (lf 16711622837) (lf 8855419039062914973748) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 945846090358997028) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 8781388847497343172622) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537051025421) (lf 6862945487022662680606) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564861) (lf 8855419052257054507084) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1126027460996972648) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 909817289648668694) (lf 2105597) (lf 2105597))) (node (node (lf 11678318759) (lf 9372080983420424912926) (lf 11678318759) (lf 11678318759)) (node (lf 129207314800843) (lf 127554154201096) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108474212521) (lf 1098962979258581000) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375457) (lf 9224317877447106904090) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7527046280383705464964) (lf 9371900831738748370960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405011) (lf 8855419034664868462636) (lf 12282405011) (lf 12282405011)) (node (lf 64327135158293) (lf 141298250317846) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 8560036924712169029644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7822230220957885309074) (lf 6346436651858344083484) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16845889723) (lf 9371909859828724056118) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195859) (lf 909818394999078950) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578791643) (lf 9224317870850037137422) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 52228882915351) (lf 7895990176750040891422) (lf 52228882915351) (lf 52228882915351)) (node (lf 14295867593) (lf 9150548947436481200212) (lf 14295867593) (lf 14295867593)) (node (lf 17114587351) (lf 76967290437640) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 1044943972181000214) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160359) (lf 9371765736944066543656) (lf 128105521160359) (lf 128105521160359)) (node (lf 990906280989769868) (lf 725164211797442572) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7583932461) (lf 1098969576328445960) (lf 7583932461) (lf 7583932461)) (node (lf 3473785) (lf 8781541981979301953572) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 188425) (lf 7895891089861657165840) (lf 8781541983078813581350) (lf 188425)) (node (lf 97318390243469) (lf 9372026945722454507560) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717199) (lf 725164211931660302) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 1126015363751493640) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 8855148807692109463576) (lf 1187857) (lf 1187857)) (node (lf 16443220149) (lf 9150485876150976970798) (lf 16443220149) (lf 16443220149)) (node (lf 65427317907539) (lf 747682203089248282) (lf 65427317907539) (lf 65427317907539)) (node (lf 69277286588470) (lf 9076870017950147264524) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 1269787) (lf 7600896313666168111132) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 9150566947541339553850) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1157559257941311558) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606975676) (lf 8781388850795878055956) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319071) (lf 8855274911780210950174) (lf 1319071) (lf 1319071)) (node (lf 14362935495) (lf 9372081016405773746266) (lf 14362935495) (lf 14362935495)) (node (lf 1810593) (lf 1107963581577674760) (lf 1810593) (lf 1810593)) (node (lf 3424565) (lf 1099009158747635734) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624254603) (lf 9371648630159615164432) (lf 9002920943954426413126) (lf 13624254603)) (node (lf 97318524477583) (lf 9297978762848117375020) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 1107974028549603342) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 666609712141336588) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403094675) (lf 7896134288639582126104) (lf 10403094675) (lf 10403094675)) (node (lf 3825655833) (lf 9150666020136072118318) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 1157559254988521498) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528440393785) (lf 1125977980355657742) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120409073868947) (lf 8043735265026314502172) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 9298239987019668127816) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1071972167417741345) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824383) (lf 738675003700232214) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125906229436549) (lf 8043744273325080887326) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 141296773742600) (lf 1663051) (lf 1663051)) (node (lf 1876133) (lf 127550328324104) (lf 1876133) (lf 1876133)) (node (lf 3359055) (lf 7748380193164053757978) (lf 3359055) (lf 3359055)))) (node (node (node (lf 95118293049483) (lf 7527109330774125920272) (lf 8781695129655400267858) (lf 95118293049483)) (node (lf 7583703081) (lf 9298077842039919706156) (lf 7583703081) (lf 7583703081)) (node (lf 118211795902611) (lf 1044923634168954900) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990867) (lf 8559982881516640485388) (lf 1990867) (lf 1990867))) (node (node (lf 117110136283283) (lf 6715326497336932417564) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 9372080995515052818484) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1157552658589745188) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979483) (lf 7305658328797149446158) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280076) (lf 6862963501421172195358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 9298239989218691383372) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 1157559260625666158) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 1098968476816801814) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 8043555127638289121320) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300426) (lf 134151224066056) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835670185) (lf 909817289648668680) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490145) (lf 9076870025646728658970) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1171471) (lf 9298140877041540218896) (lf 1171471) (lf 1171471)) (node (lf 16308936851) (lf 9150666019036560490540) (lf 16308936851) (lf 16308936851)) (node (lf 14564368595) (lf 141300532297750) (lf 14564368595) (lf 14564368595)) (node (lf 139104664461525) (lf 9224119711366920847372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080579607) (lf 7527046286976412385308) (lf 2080579607) (lf 2080579607)) (node (lf 4094124085) (lf 9372080996614564446262) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 1044926383820439590) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134042) (lf 693635708220522516) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 34636696838159) (lf 9371729702649489375262) (lf 34636696838159) (lf 34636696838159)) (node (lf 14295834757) (lf 9298276022413756923988) (lf 14295834757) (lf 14295834757)) (node (lf 17114587295) (lf 945832893064773640) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 1126008766681628694) (lf 3522841) (lf 3522841))) (node (node (lf 1044931881915957412) (lf 7527172394363048755240) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 52232104534087) (lf 1157515273583230988) (lf 52232104534087) (lf 52232104534087)) (node (lf 7516815404) (lf 945864778902454280) (lf 7516815404) (lf 7516815404)) (node (lf 3391869) (lf 8560199067492894195748) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 319503) (lf 5829873768000938803216) (lf 8560235097389424853030) (lf 319503)) (node (lf 96768634421388) (lf 6862972516317008347180) (lf 96768634421388) (lf 96768634421388)) (node (lf 8781650092566125297862) (lf 747686058359308302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 1126027458379579400) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44531361882121) (lf 7895963151853741735960) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 9298077843139431333934) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 891801247240732698) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 7453151216593801478158) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738740763) (lf 8855274910680699322396) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 9372026955618059157562) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 1157562556476244038) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243729007) (lf 8781397857995132813332) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1351717) (lf 8043681222930297585694) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 9372081032898448162936) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 747678904554258440) (lf 2105553) (lf 2105553)) (node (lf 3506491) (lf 1126034055449444374) (lf 3506491) (lf 3506491)))) (node (node (node (lf 909811796654784651) (lf 8043492064049366286352) (lf 9076743949046417866822) (lf 909811796654784651)) (node (lf 131403384938639) (lf 8043618180232095678508) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 88520618328084) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731607728) (lf 738667307118805004) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14161240211) (lf 9371909843336049639448) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 9372062977818008420398) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 1157562553523453978) (lf 5973401685) (lf 5973401685)) (node (lf 66528305946681) (lf 8559982882616152113166) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8043618172539944263826) (lf 9150566931048665137180) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325167) (lf 9372081006510169096264) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1157559258746617938) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 945840589646282774) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026919682362613892) (lf 8855419026968287068190) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6040420427) (lf 88521021014024) (lf 6040420427) (lf 6040420427)) (node (lf 62129453998121) (lf 137447140933640) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359063) (lf 9224119719063502241818) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112709673787525) (lf 9371783738148436525072) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702673) (lf 9371873825534146887724) (lf 11879702673) (lf 11879702673)) (node (lf 981902380739747986) (lf 1098966829697499156) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528305913909) (lf 7305649320498383061004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117108257235077) (lf 7600770212876601507868) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228341787) (lf 9371846809433940754486) (lf 4228341787) (lf 4228341787)) (node (lf 16711885001) (lf 1098968479837356068) (lf 16711885001) (lf 16711885001)) (node (lf 68177976049722) (lf 9002758783581515202574) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 121506572230797) (lf 8043555122140730982430) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 9372081008709192351820) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 1157562559160598638) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 909818389160312854) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 7379481348182792060968) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 137449758998536) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 1098968476816801800) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3457393) (lf 8560036937906308562980) (lf 3457393) (lf 3457393)))) (node (node (node (lf 43433863553039) (lf 9298275985030361579536) (lf 43433863553039) (lf 43433863553039)) (node (lf 133053122248850) (lf 9372062976718496792620) (lf 133053122248850) (lf 133053122248850)) (node (lf 121510330785941) (lf 141301337702422) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 9002902897670079692812) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 47832447049751) (lf 9371720694350722990108) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 8043699252721969889338) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961290) (lf 1098969576328445985) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 945837291111366676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614550798350) (lf 6863008537417445982238) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369609349) (lf 9371927891819419615318) (lf 15369609349) (lf 15369609349)) (node (lf 761945) (lf 1107962482066030600) (lf 761945) (lf 761945)) (node (lf 3473693) (lf 1098989367538040854) (lf 3473693) (lf 3473693))) (node (node (lf 3959808045) (lf 8855355982071061905448) (lf 3959808045) (lf 3959808045)) (node (lf 61028197556239) (lf 1157536164304470028) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 1107994367903711240) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506557) (lf 9224281854147646013476) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p34811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d343a98af30e9e41d457b437380821d343a98af30ea22bd40658adf0b76132c3a78af706e617ac42a806515c5455e2cd836b06ca0442574c74d0ea62bcc3a88af501962b7c2dd874f15ee2ba432d9109217a41d2884c38921fa16cc6a440cb8e9a1d4c579874f15ee032c8b84a398ea21d3c2d9864b0cfd032e3a6875315e6032c4f791730e9e2bdc2cd83650bda28e48b38855005645ea3f5c037000d0dce3a7874d15ee0c1c29d875315e610cc12c81950ea22bd43a1836b0d8a1fa43f587550eae1dec3b287d302ae02942c2811702e601dc89e898881971d343a98af30e9e2bdc2f68a3922fa1d4457a87430b3616541b5836506be0dbc574865b098e14d406585b90d8a1fa43aa87bb08ea030c08a88af018e45b2065c74f0e9a2bdc1b78ae90a6a1d4457a84c70cb60dcc1b8875315e617b451c916710aa10cc0ca874306d60da41b2835f03fa07ec0d581d315861a241808d490c5a355c11f8221186a455c02d8069000e244405e80cb196e44f48848173131145ce3a6875115ea1d4c579874f15ee0da41b291730b7216f44f781fd0bda17ac2db8a3915c606ac1b78ac30d1219745ec518182ca45fe01e8006a2ef06ac11250ab8e9e1d3457b87430b1a0dac1ab853b060e16140ab834d02f6045c8555173a2fa45cc8bb517d8e9a1d4457a859b06ca0b0c8bdd0e1115d45e602d8006a2ef1d343a88af515d2131c3a78af70cb61d4c57985eb15c617b451c874306d20d7c36287eb0eae1d945e8916717b221542d682590d1245bc11291758356176a8b7c04100ca21540ca916ea2e71d343a98af30e9e2bdc1b791718bd62b8a8b7c433015145b6488806902cd45ae3f491698ff21fda8b3c59f06d60da403280b4a2cb11cc88287e8a2c71d443a985da8eef1d743bb4c6598ca1acc62c51618db632fa8afc53b02b1457605e82f2a2b702f4003512fa25e0bca8acc59506d60d7c0b380b702c9455e61a874d0b3e0dac1b48bd90166026442a514d8ca645328aac65505e202f414151538b4e42028a8cd1f07f2357a8a7c5b5210f192c843514d8e9e1d3437b851d04e5452e05f91498072001a8a3c287035145161048202a2871d342b985a2a283150c0978164a27f44fc17e82f911f944fe47a8305124544268848158a22716343a69112a27b0d5c2c68188a27704b40948006a27300d403751378b0a1cb440187cea26b1e5414651338b6206fa898c25b044144be01a800682831364247413f8282001409f512d886e159c89391150b460f0c26c838a8c871d4c2218642a25716342c7836ca2531d4c32151278a7a14fc1c55125816e03aa891c7a5069944863168608a23f0a0432b864b091d445621b91150b4544761e183eea237074c0f95103a2060d3288cc1ab03f9445e32286aaa22b0ea42105113884210942f28622a223200c3bc510f8c9a1aa2886c75d0fb5442e3ab87eaa21316143bd87f90fa111c6296855308e1441e0cc854d00d20592238c4bf0896161423887d1220b1fe43dd47d78eb61f5c2c251038f46200e4028802a203402427c8ffea1ff137c36850fd8b5e0e2287dc2ef0caa0abc13e50f985de0abc32a8282a1ef175c36950f584c60c440d58bf717ea0db2673cce719d20db2879c19b21c2166c1b650f182b20a343be90ef8fda1e5a876c64d0b5543ae6238c4906d922360cb819b111943a614f81e9037d439e26e90e0a1cb0a6407550e3855e0db2270c19b09c2044a870c19b0225437e10c821706d9437632a90db8b6e16aa3cdc8050f353c4e06080b91e2543662f185aa8e631d1439850d78e8e14ec1a681590f4a43563fc877aa1a71d2c31b834d0fbe1f843d450d18e8e1d2c2fa50cf8906118a866c5b50b55432e32885aaa19302e400350c7900a1efa862c6510d591ede40287b6a1871d4c3a7874d16da17fc5b250c18e9e41ec54f50bf8b2a163406080bd0a4942f61b4835f0026003411250bb87e20f02858c7530ea242c2139c02704e6178c3a7874d0caa1bdc27281c30ea60da41ab86210c460fc41208417083a0f0468550b987f60f0285bc39f17b942d60078006a1671d4c3a885bf0b822bc2858c5bf0b822e02857c5e3215b1d4c3a68620a157061c4c450758bda28e2139c27320ea42a632a85aaa0eb09cc3a7874d0b4e1be416b85b720e9429e00683eb071542961b4835f006e00341f5821d00e5428e0088006a14303a406b8006a13f1244229509d8cc2114284dc3ab0bb142663468452a12f009c6855095801a001a849c3e5077d42460a480d0a11f00cc048508d87be0efa843c7510e9e0a6c340507f87f20f0283dc7530e9e41fc83d507d801a41ba139c74f0e9a16a42f382730df641f42ca858d0a4613940e1835706d2090c1df83e5210e08b41158c091862422e0068033211303040035087a0fe080a842c7510e9a12b43545083854a42060608282a0ff1d4c3a785ef0be22ae283ec5950b1a148c2d485a51a5608b41018209041e084c6658bff0182002c14181bd054a07540e4507b945617ac513427385ae418416b85a5040e081483a822b0412084c6188c090066002c0e08273000d41e61f290778292013a83ad06120e70814838c20f19b541be0198006a0db32cc69584f91a7941ae10983e514a141a625986a8a0cf17bc2f88b8ea0cb008c0138c76a0c708b46435061845a081a82fc1cb03e9) (ReplayFast.packedGroup 6 0x466c8ce800d000e46a43a7874d0ea62e743a88b9b15aa1974463836906ca07cc50b803123421a0c8c783750d01463e3a9874d0b3616341b283570c8a192415984b5231d46a63a9874d0b1a0dac1ab91a784de02f4065818701f2272a8d2c0f90195468e1b2835f01720a8a8d0cd0319c6075c5ec519d8e9e1d343a98b9d0b2a16341af8357006600d401b8c2104e60bcc2938c3d163e1b6c5c8519b95761d343a98b59118e16341b5835700ee062c4e580f902d6032c8cd9095006a467464d519b8ea61d342ca836b06be09bc05c80bd15aa058c62280c5128d2ef62d785d89577466c63987530e9a467460a8bbd1576418c8cfc41d0c4d2ef6639919d182a1d343a9836906ca0d5c121841d072a0eac64181fb177a076c50b519d8ea61d341b4835700ee08ac1208abaa337419463951998ea61d342cf91130c4d465e0c9810f015246563b887ed0ec9464e5ba80e715a946462cf859b06d20d940fd83b50061463e5c280fd01954636073877b160a251a8c5c74d0ea6167c1b4836b016621f42c68429085a2d9c03083eb084146263a7874d0ea62e743a88b9b0cb619745ba80e115a91d6e1188cfc85531d3c3a68753173a0c1c29d81910e8616542c683250552055c3bc87810ebe1d6c3c287ff02fa1c442ac86d50a4e2e42154c3250e9a1d443a98b9b05721d3c5ce83070a761d0c2ca858d02362e4429386d504e61c4415487f50f3320143cc5187928e2a8602c8057154201823bac7d90ee9461601d8006805f16fc01751838ea61d3411f8622a303344469383f91a8d45f605b9148960b0c1c0ac40dd8ea61d3406e85bb160903763a9874d01ba2ce288cc36906ca446245ac5bd116945ee8b787cea2e716541b5835f230203b28b8c7710fda1f4a3acc7590ecd45be4028784a2db00441c55167821e27bc0ac515f854a1a6a8abc7510e9a19143548491089d44d62da8680a1e300d489e4acb8f662b0e3a9874f0e9a2b0c5658b9ca0eb13dc2294b5d8b5219fa5acc36906ae0d7c1b290f2969302d443e4b058b82285a4fec5b5037d03762de89fc81b71d443a780dd01b61a0a017c02f17a11a463488b8495eb1d443a7874d173e1a445c54acb8bde2a02561c7530e9a2b0a018c7530ea217843a68b9b118e285c59c85c100622f42561c5eb154317c453d40d58ea21d3c06a80d30d05280e2468a38926703e43488c8c8ebb1d743b5406180c21ecc89a48b580562f42432c36906ca07f2030c74d0e9e2d7c3a98b5915ea453c43281b515c61d443a68b5d0ea62d640308a030b7a002c3a78b5f116a24cc3828d5115862a845658adf8bc642a2565c36906ae090c123803303a209bc0034ac38ea21d345ae875316b2018450185bd044e42a42f18d47045a073c67c49ab85ae0812499c75110ca06d43a980610bb522d643281b50ea21d345ae875316b2018456148658ea21d345ae875316b2018450185bd15c6002c3a78b5f159606fc32e85b50b623522030cae300161d343a88b5d0e9e2d7c2cd859506d60d7c03086590cba196c5658b4903560a2407381630f4b123c3cbc03521110a262cf836b06d201d4039803301650186571800b0082067c3a8874d16ba1d3c5af859f0b360dac1b4836505122194059803300c224cc039853b060e06ac56582bd0f2e030c56f4797832243c2030cae30e9a1d3c5af875316b2018457a42898e9a1d3c5af875316b241d43a9874d16b210cc12c819515c601040cf875116ba1d3c5af87430b360dac1b28acb06020af414488b5022a030c14687950f2e1d543ab87630f4a1df4052834d1356457c49949ab80ee1d443a7874d06d6056c06e913d0d0626ac0b88cb685131d443a68b5d057a1d3c5af830115c6002c0cf859506d60d7c8ab80c3018a24cc0b18035160a1d543ca8288960b1d443a68b5d057a1d3c5af83010ea62d6412c81950e861e941a6913b000e2c14093831f1355455e3a8874d16ba133c15e874f16be0c043a98b59086609640ca8ae30082067c3a1858d06d60d5c14687950eaa1d8c3b787a5014a042c1a6807702ee062c4d551358e9a1d4c5ac874f15ea2d7a855c59f06d60da405a507583562bd62f68a5895e716c43a9875103d6176a574cbd90032340a571c35f06d21d343a98b590e9e2d7c2f6822114b12b7e062811511692b0e50185bd0bb635224f7c77b0ff21dba488c7590fbd215600582a28f670da41af821c8f231d4c3a8874f0e9a2e7c5cd8a7f0bd601945ae46898fc21eca341c6890b4e1a0a1b9c00b000d095e00981fc81971d4c3a7874d15ee2bcc83a874d0ea62bcc3a78af722e21d343a88af506e622bc161819301962b7c265875315e610bc5748257008201a4032891110aa09648b787630eca1d9c3aa87570eb21dec3b887a90faa42ac086425795d21d343a88af50e9e2bdc571865d15860dcc45782c30ea62bcc0658adf0b76132c217836906be08940cf81ab074a27bc3da825703ca1d743c84ae38e9a1d4457a8373115e0b0c3a98af301962b7c2dd84cb085e1d3c57b87430d8a17ac3f78ae30eb21ecc1d28ae98e9a0dcc45780cb15be00b48b3885486e72ba43a6875315e61d4457a80cb15be16ec265874f15ee1d0c1b4835f22da45cc8ab80c301c20374561891106020af436283730fd208943aa819f226945ce574874d0ea22bd43a78af70cba2b0c0709156a2db)) (q (ReplayFast.packedGroup 6 0x1ef423940df8e9a1d4c1ab858d06d6061c4e5835f02322c7c06f8b7516b2231c06387fb0daa0bca06fc74d0ea60d5c2c6836b030e272c08c8b1f0b360d9453d88c702221d343a983570b1a00c41b581871396046458f8a7b118e05ac8c480df055200ec5018c3485530aa40034a7b8e9a1d4c1ab858d00620dac0c389cb0e9e2e743a88b9b0e86166c2ca84cf058603ec07c8b850196115425a85250d161b544f7865d04da2b524f7c3070a761c448b586c085531d343a983570b1a00c41b58187139604641548b1e8ff71d3c3a68753173a0c1c29d875117361d0c32d84c70e221fec23ac7570f7a11d2154c7530e9a166c1b5836504f202e40658111055124ce1af8369043603523fbc35f06ae179c17942a981f2231a018c2a90e9a1d4c028835f06d200c41128a7b042a31ba3ddc5b707111d7e2cf859506d20d7c01e8691844203861f780d595860182018c0d50eaa1dec3a7874d0ea62e7429d819100a21d445cd859f06d60da405a887d0d222dd43fb865d15aa1d7c582804314f606ac4998b39006203843dd493380a21d343a9859f06d20dac05a887d0e9e2e7429d819101aa1d543bd87f70ea22e6c32e8ad50ebe2c140228ae30d220dbc5ba475f8ea61d343488b750b3e0da41b58051016a21f43bd859b06ca030c3af811513de231a3fbc7530e9a03543aa869116ea167c1b4836b00a202d443e87f70ef61d3c5ce83070a761d0c2cd83650e2224cc0618115118e031456a875f13df0dbc030804515862ecc0d5802b142d1d7e3a6875306d60d942cd80c3022a231c0628ad50b3e0da402880b510fa2ce4018875f0356010c53d49338daa1d343a9859f06d20dac02880b510fa1d3c5ce83070a7606442ca858d160a0554022811715c60dbc59c87bb091a120c2928d3f09f62e423ddc74d0ea6167c1b4836b00a202d443e859b06ca04545dc802d118d1a463a687530f761d3c5ce853b0ea22e6c32d84c708ea1d4c3a6859b06d60d9406180c70d211d7e3a687530b3e0da41b58051016a21f43a78b9d060e14ec0c8859b06ca05645d980c3005a1a4608a88c681ab1d3c3a68753173a064402887511736167c1b583690ede1fa406a8ad516b2231c26782c3021a042c06180c7016a2dd443e802b005a285c59c875f035629ec1b786908ebf1d0c1b4836506be0a8c0fe86590b721b1206ac74d0ea21d4c5cd876f01aa2d6446342a980a22fb206ac2bd0322133c062810a80a31d3c3a68753173a1d445cd804116b2231c0c984cf0586014456a82a913de0aa4006874d0ea646744e58b59118e064c2ca836b06be03540b18117006a44ec5508007163e1fd4095831f0ebe2e443c2855902f90356154874f0e9a1d4c5ce87511736014456a865d001a24cc00380d519152a863a7874d0ea62e743a88b9b00a22b5432e8301001a1d0c01a913b000e2c7c0958b910a621b6c38849338e9e1d343a98aa117390aa63a9874d16b2231c8ce89cb01f62e143a78b9d00a22b540068abb0b3616343b884b50182001c01980350552461a348c5f100c10aa60a380c501d631140b58c1080a300343a68753233a272c55d875117362d6446382c3099e01043a78b9d0b3616542c6836b06be445c02887711266453c3258691000e00cc01a918b02c6251c29d830722ce031c5ba82a901f603e45c280cb096a11541368b910df62c7c08d916085531d343a9835f00a216541b5800d16b2231c55d877112661a44003803502c6251c01b8659233a272c02082a9019609b46358119163d1a46060826f23521a440654933801a1d343a9919d13962d644638933235a001c13791a5191546b63a68753233a272c0198035186a32dc0b58c8a92672aec3b88051222e00343a68753233a272c5ac88c70e9e2e743a88b9b0b3616541b5835f0cb62dd424780c1000e00d40b18947231a046408d8b1f172209b422a80cb12662e128c6ccaf0d6632ea632cc6518c11dc63a8874d056210b632886aa80a3445c006874d0ea21d4c5cd8b59118e0b0c267819300821d3c5ce80c301720a648d680070066462c087876f0ee21d543ab877b0eca2c144a3805700a2016453d887d00c2094c21680a8a3171d4c3a6859f06d60da41b281fd0166285c015887ca22f16bc3a887530bb20eac3a687530b3e0da41b5800d15762bcc88b91a3000e00cc059887d006e0d941af82a3235a030c8ce89cb0ea22e6c5ac88c7099e064c020874f173a1d0c2c6918b08422d9c2b0807d0b0a30d43e8865b0eaa46345ba511795762bcc3a687510ea62d64463874f0c960a742d6867f0bb246ac1b791b104de46a488b80caa36300342cf859506d60da41af800720fa00d40598163235f087403a478d8fc21e328b3c19322cd46b63a7874d0ea62e7429d8535128e039c5ba51178d221d443a691168d231d343a887531736166c2c68c8d096a1a428d5c7510e9e1204324867ea34f1fb43b851a18b3e0dac1b48087016546768789095233716341b58357017a061a8c7c009016e001a4f7c9470a76031458289ef02151e9e3d3834ca1e30dac01990f0824f16541b5835f024e058a55dc00d0e9a1d4c5ac88c70b1a0dac1ab8abb2336467400391a1234e02e43a987510e9e1d3456a91ab0b6a463c34051ab8e9e1d343a98b9d0ea22e6c32e859506d60d7c63080c5017a058c4a351a196b22aec3a68753118e) (ReplayFast.packedGroup 6 0x592550c0f122b203d2124c59f0b1a0da41ab824894f719443544249884a092450bc74f0e9a2db40188ac10c021d3c3a68b6d0ea62b04313807f18611da63ec87689407096421980a4924b1d4449249f586ee28e206cc0d90e9e1d343a885b3210e192c33f836f15962d7a4a3c6450d5103663a880d90b6624963a985d881b30dac501835f0b2a03640b38163118f00d4006915a90fb22043c2c8b5143903663a6874f1406036459f80310e9e1d343a88b9f0b7631641b5859b06ca04545e888c7119903663a6874f0f0a2b5c4a58a030ea22e7c018836b0b360d9408a88cd01b2003443e8289223228742de8c5917a2231e0818c8290fb1dec2d98a030ea21d3c3a685950b1a0dbc1f58b790cfe031c3238c5518ce314429084f7172d1e162d987510e9e0a1432586808ecf17bc5af47618c8a0d0e2d685aa82a7065403e8561014a1d843b388050fc21e143bf817f0686054a3fdc0310e9e1d342cf859b06d20d940fe83b5143a00be0178b3e8f7b083c66b479580124322145c20f1929036e01a918e81b3036406a828b01b616cc3a8874f0c9602f433f837d000d1e06018874f0e9a17b4021894a8ef716cc8d5476f8c8a455c233867e8ebf02dc85a47558fb21e02070c64b0b55036e1af835701c20bcc2cf85950c8e036c34185e707dd036e06a914f01b51a0e2d985aa81cb03944a18925023e23b2072c0e5133a046c58d43cb996618b465740e1879616541af828b0e9e1d342cf8369229e192c10d86830df2179c070468386be0da48a7821b0b2a163429290bf000e03541bf91aa879716541af836b02ca1d342c6835708ea453c341875516360f2c492475586be0da48a7821b0b2a0dac0b280310e9e1d343aa8b970bda29d23aac35f06d2086c3a7874d06ca0d5c08e894b11fe1b6c607820d19cd1a0e1af836904361d3c3a68bf1197e32541068a8114ea1b6c52244758e9e1d3432386fa8797046c0c3899c85170da41af822105150aa608f8cbe85170aa401d828a85531d7c1b4835701b20a2c06a83cb078e0f3485682470b2a0d7c1b5816500621d3c3a682a9129617b447f42a986d644f42cf8369016200c43a7874d055217b44408ac116da010c03f8be4855300c43a68a5f145a259c53a8601023632ca145c59f0b2a0382073c0310ea21d3459185bd13e9039608e81191389036e1b4835f044903661b4835f0441027e17282048093027c41b804910a5027e022804711fd01463af800680630a2c028803101b2302a018c0510e9a1d4c018894706be16541b581670e9e1d4404f848d0d05027e3a687530062251c1af80510b2a0dac0b380e301b6027c8ac859f01ce45cc1f740e38ea21d3c07180e50d0503663a687530b3e0da41b58051016a21f4145859506be00c44a3816717b2026461a80110e9a1d4c1b580510b2a0d7c018894702ca00e48ac8006813f1d343a9859f06d20dac02880b510fa0a2c2ca835f0062251c0b2915902ce280c5ec8c0b013230d404f8039142e00ac46380d9000d0a2e1af80510b2a0dac3a687530062251c0b3874f173a1d445cd865b0cba464a04fc74d0ea6167c1b4836b00a202d443e80d506be1654018894702ce280c3a78b9d0ea22e6c1458ad50cba2f646058099186a1654028835f06d61d343a98031128e059401c816722b20da4154403180a21d3c3a68753173a1d445cd859f06d60da41b2835f06ae00c405a90f310fa231c04f8061008a2ecc081802b17d2285c5018c0b0cba2b54561828b86d20d7c8bb409f8b2a027c028859f07dd037e65283e517e1027e06f87530e9a027c5c8851f217e1d4c3a680df022e11d41458b7488eb1d343a8875317360da41ab835f06ca43cc46384cf0e9e2e74183853b0322196c063815508ea1df2145c0df007a001c233874d0ea60da41ab835f06ca43cc463859f06d6014405a887d01be027c5c8851b06ee2ce401684511799027e06f803d0e9e1d343a98b9d060e051c3a88b9b0e86166c2c6836b06d20d941af835709ca027c2bc85550ab2154c5b389cb170a062c20884b3097202fc327868b02861dc487988c723220b0c2dc86c30d561fa4136875515aa1e5432e80c50515027e27280df007a051c04f80bd0285027e27280df007a045c01881470ea61d342cd858d06d60d941ab80bd027a062c3b78111013e231c06280c715aa2dd41368275019603f45c287510e9a166c2c686ab097210441ca8377000d1dbe06f803d0eaf02f485142a9800e003c112409f80a21d4c3a6859b06d60d940888be9013e231a06fc03100a21d4c3a7874d0b1a0dac1ab81871396037c5c8811b0ab22fc415488c701f2032c04f80c515aa1d5c65f85e704da1bf23abc74f0e9a1d4c5ce86db04da2c7a04fc74d0ea21d4c5cd82c3099e1d3c5ce83070a76064402887430b3e0dac1b481550ef61d543b787d1021e161404f8b4885531d343a983570b1a0dac0c389cb0236166c1b2875681bf1d343a9859b06d60d9406f82a9118e1d5e0889189140632da154c0df0e9a1d4c1ab858d00620dac0c389cb0e9e2e743a88b9b0b36165407d80f9170a032c154875716ea115429284b50bce1a9437c47578ea21d3c233865b018e32dc622829d0d050aa6018874d0ea60d5c2c6836b030e272c07d87511736133c06f84e50e9e2e74183853b032229ec5ba865b018e05543be875708a6))) (q (q (ReplayFast.packedGroup 6 0x18458186d715fd289e0138d089447289c2fe8a2291eb28ec47a8045109129361098bfa92671d344998a5e936708ac10149338b3e0edc2ca83ef0ea6293452d8a230bfe2b52041c36900ee0d5c12383b70b2a16341af82f30a4e24cc0418a89160e08c44d94083876e16542c6852706d601dc89e83ff136626540418a8a92670edc2ca858d0a4e0dac03b913d0e9e1d344b6823107fe24cc5558aa915461b641544a938dae290a08ac3b70b2a0d7c08a859f07de1d4c3a7858d06ae0bcc2938b1f153e2a4c5608b2396022bde2f68b0295830edc06f84fd14392a4e3a9874f15252a7e58f859f076e16541f7874f03fe2bdc54f86d915812c7e1db85950b1a149c3a78b1f01be287427e8a80963f0edc2ca858d0a4e167c1f78acb15812bde1db80df05ca287257ac3df07792b8e84b8cf095af084c6044ad587ca3022565ca3b0dba2942560c3b70b2a1634293859f07de303c65f906b042628ec08f895895272c542f68b18950328fc36c8a72943b0f946074a178c06180401849b3996613f46af496d99660b946af494b80fa01fc4b849338ea61d344d989af0bfe25b2492cb53169e17b452848cd80c21d4c3a78b4110fb17f452685ed16891fee87887530e9e2a944d78b6500f621a402a8053168217c452d47e195262cc42ff8b2c8fbf064406382bf021d19ae33586770b551efe2b487408f6b10f429f85a28c6f1d2c31b47858e9e0b3c33986ce82cf06640b3421b86da0a3c10d476d8ca203d6060846481df03d400180ee8ecf161c2c583ee8d23134c2b684370b45128e2c2917b0301054e007913282270b0c267858522e2042a06cc03707ad00be01780d9022600cc01d81158b3e16541b4835f0d21036606c874f0e9a1d445cf836b0b3e166c2ca836906ca0d7c00680130022059c05a82a3022a252c4408ad7119a03146308bb90cbe00b45bc8377167d044e00380b902a603643a7874d0ea22e7c1b5859b06ca318408a88cd02262de432f8ad704de466c57b8c4101f2273a0a9c74f0e9a0dac2cd859506ca0d7c0618115119a044c5bc80c712962b040b3411381b2166c2ca80c1091d04063a9875107562ef2017c15302260eac3a7874d06d6166c1b28101005e1d3c3a68751173e00c41b5859f06d20d9405981fd10f9044e08980310e9e1d343a88b9f167e16ec5e887510ea62ef2089c74f0e9a2cfc1b5859f0b360da41b280b3110200b4080c1131199014661a8c2d0d6630e2017c0510e9a1d3c2cf836906d602cc4408195005e030c0a9838d0b3616341b283570226062c46689cf005a00ac59f8a1d02020e445b68a1700fa305407c8af703960902080c74f0e9a1d445cf84cf058603641b28357171603ec2ae8c8b02161db440287bf09461a2c3598af519062bdc57982b280a31d3c3a68751173e0dac2cd83650226233426782c300621d343a7859f06d20dac059888108660964017800f01861d445cf8101232e1d9c2dd85bd167e014450e476782a62f441d587b484930b040f2402f8e9e1d341b5859f06d200bc0598880805f054c3a7874d06d6166c1b28115119a00bc020800b04922cfc3b38bb9005628741d580d90e9e1d343a88b9f06d20d94632877103f51e0632790848ecf1d3c3a6804104922cfc1b583650b360454466809702a61d445cf803115820eac3c0878484931d343a7836b06ca166c08a88cd0ea22e7c3b58030805f1d343a7836b06ca166c08a88cd033e00c42ca835f02ce1d9c4a580c7018a2de456b85b70492010c0228a8116be06ac1b78a1d22c600ba124c74f0e9a1d445cf803106ca0d5c5d9876b00562cfc50e836f21ea03520a9c74d0e9e167c1b4836b016622043a9875104921fec2d787df02a617623efc36906ae1d343a7859f06d602cc440858d084a091c50b41538ea61d343a7859f06d20dac059888104921fec2d78751124a176c2dc8153006210cc12c8b9f0e86166c2c685fb233218dc0e587df15ee1f8415c89330fde0dbc5bc84c70d861a2c25c8af4924b1d343a7859f06d20dac05988810ff616bc3a9875106ca07cc2ed42498e9a1d3c2cf836906d602cc440859b06ae24941da8af3049209048cc492582a61d343a7859f06d20dac05988810ea22e7c0188b3f0b761ed46168bd1013230123dac5b712491d9e5f48bb9013230420a9c74f0e9a0dac2c6835702a6062c4e741538f6a00240a980372191054e3da80c30e9e1d343b3894b008200c42cf836906d602cc440843304b21d4c2ca858d08422db403e81531852045c08d8119172e2c942938c2507f21bd43108c3095770fac01b806c8f6b1d3c3a687670082167c1b4836b016622043a88b9f0062166c2c68365022a2334006876b167e0ed43da802b143a1e046088c4d00fa2db4013842118922bcc85247b58e9a1d3c2cf836906d602cc44087670b3600c43a88b9f00820d9408a88cd0ed62cfc1da85af001a1d4c5dc87810bb51dae267843304b206542dd802d01520e943b587af0f691d9e00687671576001a3b3c74d0e9e00c402b80590ece2a0255dc0b9001a0dac2ca835f15752b061b5859506be030c55dc163154300d48ad4781818603643a7874d06ca0d7c4a580c7018a2de456b836f054606ac03a405180821d3c3a68751173e0364028894b0f0201145408b5f03560dbc56b8aa116f2197c630405186d616541af915900a2) (ReplayFast.packedGroup 6 0xc6438d51ab88de113a8d4c2a5234b074c8c9c22704054646103822703a5463e1f88394a317191c38986fea313119c1c25187802a36da8c0c1a522ef080c886c1d5044e073a84ac03521293eee32386829f4708240e04f1d8bc6325a0eecf1d03ba3e8c86e8fbb09f20efc22883df07ca119c738800b22e143762f190dc8c6b18d410585f69f47045c7d19177221a441c152829b0d321acc817517b8fae20328bbcfa30bc60ad632a82b4a2e71acc34c82a522a945c62db838aa2d70a6c8835167801607028b1c6950b861c743158620a2c316dc009838a9f4712747d18f64a2b30fc41cc4fa3893a178c64b8f67220e1acc7d182850cce112c1df51418d6611bc3334fa387be0f94720800b0b6e0e2c1c3846707363e8a89ec21307ca17e2899c6b31f47198c2f585c283bb07747f091331f4613e440283c1092212641f883991fb144ce32a85e305e2455415290870ff1445e1cc90cd87e20ef278ec1dd1fbe3c748838fb9219a2012883c65505e202f41404f1d85360a648158f1d08de433422750f78026070287ac38f077a0e6c1ef8386a19b12747b14c978c8e4332191c3e507790ad61789155054a1fe20eec6d5041e43dc1528203040a434487a8805220e325c0d48323056a0772886d1551f75325e8aa8c9683bb0bdc173879b0f4607740d25107a2aa3ee287ac499093a3d7424890f4a1ef083c1018205044e0b5c87b8805210a3eec32a80bd160943fe2f18c4d0c52139485d50f7893212747ae849d0922083c10290f583520b5c1428655050202f41cc8f3921e30fc486bc4f907812cd614281a8960b06a44f7c2850501201627c84528ff31a6c229871d09ca1c0210dc31104351fb63a389ee8227064c08947df8322435a3edc03d16691f6626487de8fab064458247af8ea243da362c7490d891b0e3a486c282af06440ab4155832205520acc19102b11cb63a2872c8e5f1d1439747298e8a1ca2395c7450e55028e0ca80a28d831d2436040a9832a02a2052c1950149043e0c9810e8217064c085410d83260432388c7470e211e863d787a08f071ebc3c147cb8fb21f2a3c4c7d90f111f063f687c08f631fb43d847c78ff21f1a3cec7f90f391f1640287c48b0b1f6c2c247d38faa16123e8c7d30b091f3e3e885848f571f3c2c2434d8f560d323d4c7a9069905f60c7817c82ff063c0bf40a7832a029a0c0c18f03011efe3a687bea1d31d4487f4abb801a2aea3ddc0130f75432618591309407065450150c38332450285ac00f21d142ce50b90c2816b067405a40af833a02ba059c19d0165058e0cc8162816306740584165833205920c5c1970315061e0cb81868c831d4c320463f8ea618fa31ec7530c7918ee3a9863a8223066c088471b8e9e1c6a369c7510da51d063a687408da31d4436846cf8ea21b3a366c7510d9906160cb81848313065c0c4473f8e9a1cfa39ec74d0e791cee3a6873a8e731d3439c47198e9e1c6238bc74f0e2d42c618b91068f171fb43c550a58e061bfa84bc62b07e218923d6c34d0b0a44343d65087893a3d2a842c69b08a61c742728c4ca0d7083c10147a38f460d3263fc34d0f5e1eb2632c0231ea131860118f5498a312747aa4c4d8bc61bf438185f5189318ac3114c45883a0e62620c0231ea5071e1078203038e0692608c1d917b3083c0d2424b89ee0f02122c24506a6092a573c01d18792b963a780cb15ce1b5c57247dd8fba1e4e4028792979b006c5ea4bb997c2005461e4b9f804a008460a4b858ea21d342cd858d17092e6e37b8b9789ca0f0224fcc39093e30525c5c7051a912e16328906893cf279c06e436b86d6167c1b480b296c718b468a4b2f8d661a624fdc7050cc527e63a989f913f617042de8b2c93f71d4c3a88b630b7e2cba4f3c9e713f52cd628d83dc954f1d3c3a685190ded279e34989e693c31d4c3a889e1154e16f4552451f8a3e09ca506ca0d1ab5277e3a889de93f31d4c3a889f8952f147c37b49e59a3e2cd46b449e38dae35924efc9e3152e27942dd89de94171d4c3a78aa50bda2aa23adc22b0eb527ee3a88a0b13f52dfe1078204966b12646a14a0d9a2a126469e4a0b8ea2282c8588a0c93f7282c59a85bd13f528463a8874d00622e542de8a1096fb16542c68527017e14825bccd09004632425b6c7530e9e00c45c786d916292c9627284529413196c5044b138e0a1b7a3f0c7530e9a1f82588c74f0e9a2c945818b130dae2c42370c71f0dc12dae2f5806096cf13f41e04b258e9e1d345928b0e969313ec22949e38ea61d444f14b4596122d2468d4b09968a2c225afcb6b154e17fc5b14b53841a08125a4cd0f093a31da5a2c499093e31fa505c75314152cf611382069667349c8c083c0963f0fc4113862696171d4c3a8874f163d2c266a0849b1919286e68880251905282e50590b1166503763a8874d0062037450d85bf16792b6e56d8d1e952f16f42df8a9693c72adc4f185c115292b760128c7295b7009464849ed8bfe081a4f5ca170ea61d3458485ff1615279e3a9875113ce42cc56d85bd15b9279e3a9875113d627b42dd89e6967f2a3436c8ab8940f1b5c1e049f9940a281c2dd89f894371d443a680dd14352ce60058cda941b16ec5064b319ac21dec6a04b2596fa1b645bf4b1f973228542e08b3696071b7436d802e95570b941034aa38e0a1acc5904a9f8e9e)) (q (ReplayFast.packedGroup 6 0x1f76118820283c30ad43ee9203056a1f74843838d03c2471c7ef41e1856a3f849078cc5198218b47d590150a720e8c1058211077a0efc1fa84e703c1483e27683fd0781405635c85c3098a113a1d1c62d0a723eac105821107c60e8a7d5c22f0e4e181a29cc62d040a080c2fa85f7063a08a429c82fd07470f840f0c7ad0fa61aec34485c30b8a07841d147dd841e483c2d28fab040a080c18e90150b72482c3ee521b87ca485280ac20f04060774905921507ca40541fc90f5001a483600d8d72a417126424e8f5c9f57483c2d2920d1f56483410781dd040648541ef83e52416005c2278d7308ce484e006838aa41f483c1079213040a080c18e921b0b7216bc3eec7dd242a0f7c1f2844f08ce0e2c1c1800d0736485c73447dda02e114c90e83bd0bee00841f982510c6e1f7411a521da4220ee41cd838ea437405490cc025003636ba80ad01519be379290bc3f9071d484e90791c724253eae1d5839507e23eaa909c20f040607749099215877a18042fb521383ba083c10282d707be0f94905844f08a6119c27280171bd635cc316800d0bea0e2c38185a70dfd48461ef83e5070e0034738520f893a12647ae920d893a12445ba920b9ec6337c6d752098f120d32903c49116ea1fe2902c0191ba9480e7ec80251e9548061dc8452a3ff0f7c8e5c4670715471e1d5839507e216bc7d551c38bba17641698faf89aa1b3a7d5c3bd1edf0f7c8ef8382856b0ad42f1865513652dd61d58396936716bc2d542b58bf60ad40ee444b8736119c1c442b5856a195460885e3214a112c4028fbb16ea3ebc3598699054e3cda225c6551822178c85287f9093a12442f1839707323eec1cd83f107820ef427c844b226626cc7d78cdf238d26ce05e90952396337c8e142b59366178c7b78805056a009c7e24b35966a441a4d9c5e30caa16ac85285b3136620147d550a584260f9485291fd89ca0efa7d5c2b51f563f4c72b820f228e080c786822b017241f475f49b3892212741cc83f1083a0f0427c91fd1f563afc10789b2a3fb441c7a9828523f7083c0d451f780260f7c1dc917108ce11328eac0cd23c646a48ed847523aa47d41df84ed09ce47dc00985b723f608240de81d523fa1acc824801b1c4147ee2fb91fb0b7616fc8fe51f78daa47da852c2050bf20b5c85251f7802647da8fec5c9073647ce8ef87baa3ab126424e8f70a353004c27c83bf08a20f7c233917088eb11d440291f323aa3f543598699173a46a28eac475002616dc8fa83bf077a13b427383f1072a0e6c8fd8209173a06f435981e71aae35548ea51fb8c6a434410182050bee17e4113831d0c660bf40e781d50b92354e35986b90d76354c3d651f388ea004c36a91f3002620148fbc5b723ee08248fcc29b038147de31a8203040a089c0e982a50bf215f617e857ca3eb004c8f9c3df23be45c223ac491093a0e641f883bd23d63e5c24e849107320fc41de91ed04060e5c11381cf23e6079c00983df22e20ea41d3848908e947ce1e084f91e8547b600985b7041247b48f7c1d5037911d61f883c109ca081416b847523de47c664285a2a3df0fc41e084e505ae11d42c791d4a39f1a648e782a503aa07428f6c3df0bde0e1c1cd85c6a3d7004c2db83df22e20e1c233839b226547a63598666a3cf38d400a91c2a3cb0cdc1b650df85360a8487d90df0381478e8ed91e19f1e005c70c51df88ce113a8eec2eb0501476e86e80cca3b3178c7dd42a1854207a44fe51d78b6e43da8ead155220e0ab4157829306d92a860058aa0a3a71cd431051d1806a002c2db838b070e136424780b302be01b23f4c7e922d21c428e4c239237f079c0e7469787da0e2a066c6970199337e10791c4819b033466f51739fde09360128f54819b46f406682131cca314440288c71f5903368de8cd919b61b541028203044e074c0e782a5058e314440286991f5a1acc8079107055e0a1414e82971eaa3c5c1b6824d0afa377417d81030199337e8de900a8ff3126424e8f4c8d2f46fc8de85e30d2e20148b9820b0422472411382070ff20a940e881d5239e1acc66f821316e9473e34a85c50e3a18ac2f791cda19a18823fcc2d70d361a6419086b308a613b43fc51c983a6073c152869b0e3a18a43118ac388722b0a8b9c6972109337e7dd8fae973b1a6415281d103aa17242e2839b0bde1e7686683948afb1a6c34c874506421aec173879b0f3a1e8c403857d0e5d1fe636a869b0d321fe43a2872f0d76191c4078cdd18fd2dd605e917323912b0e13591288d2f46f424c849d1e9a127424891bd0bc60e5c1cc839b07e2101c20c83c1077a112c34b82090bde17c42e185c70d661a340ea8ac3039e187c30b8b75173a13642a3866b19be168a34bc5e3040a080c16b822703a643fc152871d0d2e1acc8e5cfbb1ead47267dd90951ccd457e38e915e98931a5c2e2871d1891471e7dd8dcea38b077c0d251c39f7635f28dfd1bd237e3eac27c88050782124424c83f107323fb2842c20504060b5c113908523830a940e951bf8bc646f48e082131cc6036c78a91bf089e11bc7dd900ca38346f4102820305ae089c87f81d30e3a0a9434d91bf893a3d4a7b7c499093a3dba8dec20f230146ee40291b9878212448ac51b789f246d685d839493df06a416b89eea36708fc0e751b1883a0e5284bc203077a17dc1139096a35b) (q (ReplayFast.packedGroup 6 0x1cde06690030bc61cdc1de83f1072a0e641cd83ab092240048b186b31f76401239bc0cd07be0f94730800d0e6e3f8e2d783ab070d1cde06683e51cc200341ef90030bc640047dd90050d661cdc2f785f10b86198c1cd91888e6f081410182d7044e08ac87f8ecb0e6a1cdc20e803320fa025405e818687db11c41f68fe088ff02ec23f846287db03347ee8cc71986194c2f189b31fbe429472e800d231648441de83f1072a0e641cd83a9074e124425591630b461acc23d83ed1fc616cc1c552119986331c1ef85ef235e0e6c2e186b31fc6481e2d98481071546be1ca8419235d462e0668fdd198e330c32985e313663f7c8528e5d001a0814101909705ae089c1ef90ff0e6a46bc1cd83a9074e168c608918b23823f8c24883910d66458a8d7c385072a11ec23b84070b45404e27284911f4911c6066847120262c16107820501820b5c3298b04a027071c662d013003637a2660ccf308c5304628385110b452ef61b3835d033206748d7447188e2083c6088bbd0b5e0eac1ca83f1077a33146609210a3bf0fc457a8386a22b03042314bbd841e081410182d7044e43fc38e86950d620eac1ca86131779408e73685af075631360068386982331347b7820f1982304470c4f6fa052337c6f64c4d989a11c47b7839509a6178c856820f040a080c16b82270c4a18a4315864308861cd41b385a32046194c283921d0dfd408e269868b0969403680f8cdf1bd13dbe20e84070ada0e441f885e3201a1294329820f040a0b5c10183bd07820f7c1f284e50e021bfc3a6871d0e0617d434d86951ede08ac1538c111d5d3dbe0d285bd1ede33dc2d1800d08f60e12806c20f0406089c10282d7019a0ef487f83df07ca1c7434a9115203e39b4359800d204616cc1c34c4d96ea0e5c1cc83f108e20f042728c4d201a340632980f4989b0fc41e084e5041e080c113820505ae178c626871d0d2a470420e82d7019a34043598ee90456407a238c49116ea12442389116a26712047d6c46119e7000c1c5447189220e641cb83f1078213941cd83e1041e434424880cd1f5a451c67984710ca6117423280bb08ce44cc7974471a0ae34dc2384cf389ca0e6c24885e3083a33cc8e0c65308ba0dd42d54cf3841e451c1f08203019a33cc88ac22b18223ba2679d01f19e611c623891329f5b0fc41e084e5041e081416b8203019a34047d680f5201b03348108c1120ad3eb6329864720b534061f883c109ca089c10783b70bc643fc20c841d0e9a3404660822b1f763652680cfbb1a02408c329845d08f644527d2c65308c93dbe718822b1cdd1fe62f18b348dfb1ae41d141e1802a3b1a066c7f9019a0784234c3f90779078637e81e108d238e67a68cdd802e37523fcc7f903c20f7c1f286fd019a11a42d791df07160e0c006839b242e397a3fcc6fd03c21fe4234c3ab16ea0e541f884690779334e2ec84c5887218fa234c5af09223dba0f0c6fd019a11a43fc84c503c2334c1de913d0c06089c8e0869a898b1bf406684690ff20784670820b042217bc9078fab19a60f841f183e507be113c2298467077218143048745044e073c0ea92010b8a0e6c26286bb070a1eb40068bf299a73fb40128f5288d311a40f080cd0dfa0ef41f88395073611ac316913d221a171a235cf53002e376a234ccdd03c20e3406686fd19c2082c10885ef241e3eac2348fa50b66483c1f283df089e114c23383b9071645b4302800d0e8a398c5f98e3908d60e8a234d20f0bde0f841f18468973b1acc5ce4469889e114c23483b90c0a18243a2822703a60a9434c86b70d66334c3d64fa5871a093480686b9173933861018205044e0b5c0e982a50d361c7430185ff243e0f0266ec49107320fc41de81e109220e5c1cd839907e2127406686fd19ba17bc302868d0b863d4a66ec491072e0e6c24e8203044e073c7a981d5240109368068cdd19c20e8a066d20703c21bf4066824d04263eb47d2915f804a006c6d64fa5a446397c40292251f4942161df8203040a17e4272822705ae1c0c0e9915f0df509360f09221240e1bf491390850499489e8428feea44b036c8d58f0ea4473fbc8ec8ff0a443078406686fd1f5b0eac1ca83f1077a0eac2d783df07ca3eb41c3841d001a38ac00a8d70a40f078406686fd240d487e27286fb243b1c0c2fa52018c5a171a8e3c239202b07b40e7415f827a06640af85a2966b191c1a146fda37a07822bec46708a10ad62fb85f304221c420f0c2b503c22cd42be86fd238e40541de83f92409471e37e87f8a27b18b430383bf040e17cc38e84e505ae1c0c37d4c51874e0e5237ecc51045a081c16b9015077a0efc1f884e50dfa18b42fe869b054e3d4c843c3ab07291bf62f986070e061c7437dc6fd0b521bea80ac22d040617bc900860898a312441168b7518a218b46204c518922182430383f10d1a0e4c00c839b0b86376a2becb350afa009c7f7457d98a22cd4402857d0b5e0eac1ca83f1077a3eb61ef83e5070e0034732457d9f5a1b5480580bd22aa42541528e6504260f9489e82050c6a15f2628cc51166b083c101822d166a33040138dfa998b16bc1ef83e5070e00346bd4cc183ae069259ac20f040608b46608805166a16bc1d5839507e20ef41ef83e5070e00340d281d71af52cd61078203045a304459a8fd09983083c101822d092212745ba8c111f1d) (ReplayFast.packedGroup 6 0x73a23ac01322c50bd623a875f05ea154681080191c210bd623a875f1a76415c69b822700ea073c0e981d503ce07a417a822703a60a940e781d50daa0efc1de86350aaa0fc41ca8399073612442e490850d361aec108832b0913440c39742f5802616dc69e8d3b1a6e34e41ef83e307c247ac8f69171070e416c10284d909120e6c1d3831d0b4617242e385510d761ae412887ad05ea0abc895475fa1ba01d223acccd08ea1d7a667c1c1050208244d5447580ea11d48f14ccda3b61d7e3af81dc98930ef422783f109220e4a582c0171b251d7e11582270ebe2c14624807498cb0a6c13f4c49a35200646e64c4189f246ea5fac49107312c1603a8f1d0bc62c1400985b707be0e1c60d8625083a46a45fa4c1b802616dc321826b04ce06f25facebf23d63b0a5dec4d318351d7e115822700ea1d7c5de868b077a0fc41ca839907522fd401c8095183715c425a4bf58032364a5dec01307be45c4233822b177a113c24e8f9723d63e3a5f9cef123d63bd25dec0130b6e0f7c1c383a7075245c48fa8489092212741cc8eb10836418c8f8475f80ea178c3af8b05802616dc1de909707e208241ca8625037a09ac321475f87ca004c2db83df070e45c423392251e3a1d7c0a08549089e12441cc841d160a00d48e8821700e52c1620e8f1d0bc62c148f3475f8ebe036c01c8e35160b47ac71846fd80723eec3af90191eba033478c4667802a379225ecde507db005c7ae41e1801641ba066c49d235502b61cd8491072d01d603a80ad019a0fb40f082030426199c1c0c3bd0bde18220f0c075015a03341f6823103c20ef490a83f9042612f20f0c0cd01820f9405683ed0702078483e801b1cbd199e1fc83ff097b3b1c8458e5e8747420c34d424d871a18b490085c50736132c1ca83a307e21c9430240ad87da01d425e80ad077a44f41f8908708d502b603a84bd040602b41c680cd0ca60fb41ef85ef0c12181c1f883fd0e8a421c1ca839907360ea41d3849108d6170c5ce86b9049a0e8c2d9877b090206346088cc0897b01d4056822703a60a9425e83bd0c770fc4301839909221a6a25ec68b019a02b403a8227039e074c06081d504620e3432983ed0bf60f9425e85b90c5a48042e2839b09961acc1ca83f107821814272872508c6120412644bd8ca612f42d783ab16ea421c8a684550ca6118c7d2847709020e4490184bd0b5e07b466944bd9d9a41f473140ad80ea0fb405684bd077a44f41f8908718823f7a25ec075015a080c10980cd07da17ec2f786090c0e0fc41fe83ff07721d1431d80c1210e0fb483e8e6307da033483e8bf717e62fd403a838d074612f462886668c77091460d8c1d072a0eac1d483a70c7630445584667a44e11ec91140ad80ea033432983ed044e08b41188ec5198e330c0608667077a0efc90a83f109ca084c2318e5d08f611dc84780ad2445199e1f2907d1cb903361f680cd231601d41f680cd071a333466786670406084c730800d22c64004316913d0c120fc41fe839507460e6c35c85c28ccf01d41f680cd0cce3f741c68ccd199e089c0e781d303aa0a94582849119c21a6434d82130c061c9473083bd001a458c37e9000960b2dd41cb90010e6f0e6c900466787da033463243ed960a01d41078203045a03341f691bd19890fb603a820f040648541f283df045a03348c09023201901d639b80c1238201d43338fef0e6e0fb40108ecf20fa399410983e5210a404c1df466780ea470439b83ed0182336c66c86530d162ef48058c4908ce11ec23b84812446403c1d386b3072e199c24882850d320a9413f4c498ca6118c91384e5074e46d25dec5af16ea0eac2528395177a11ec2409223087217742ec81ef0d9d2ef69138435070501d639b80c100ea0fb439b86530bc647044d98fbb214a2ef40f08380977b08fc83e8e671892398a1c0cdd51ae241f40108d8683c3006c0f040758e6e194c2f185ab214a470403a80c1177901d623d847706f60e041ba9159072a01d48d74bbda44a178c329846309ca0efc1e083df07e242b41ca922706f201d65de8bf480e301d40008070a44f194c2318461094a3042912c40718a1488e60885a309563e92910c6ff0df20cec3df521f8e021bdc187871aa43b072c2f0521383964692908c3150e354566272845522b20f02901c2c90d9d477e20391cf875a0e528e0d1bd07d946be20385e30ca646bc8a1874f0ded401606082808e6f0fb406691bd2006178c0668fbb200a4294730800d0e6e40048b1918b9fd6462600d8dd8a2c716bc1d591df07291cde3598737044e08fc1018ecb239e12448b180211fd5458e1cc839707e20e6c1de85ef0b8531263598737839e074c0ea82a518910fb639b802707d94536231838308e3139484643ed8e6e0fb42389204a14b178c10983e5212d1cde1f6847124050fb61f684710e6e429463050ff8956168a852c6530bc642948a689b321fe0ef41f8839507320e6c1d483a7092212ac62091630d66462c8c483710b55462e0118e3ea31300345de85a308f60e2c2d980231ead43fe32985e3214a45341ef90ff003e0e5420e8c1b1c5600348d750ff8ca6178c85289b307be31041cd9189073212448b186b321fe17bc2e381db1bbe35c42d98481242543fe2f1820504060b5c11390ff0e3a1894315869b038a171a8c4c5e307e20e441e084e52381))))) (q (q (q (ReplayFast.packedGroup 6 0x3360ee8075002616dc14781410412082c10881c1037a075405e80cd092618b48f685c5227a3eac2f983bd077e1d2435d86b903fe14c41fe83f50f5a063c0c88121194d03368d4920f07020ef41df83f907ea139c066862d240217147d5839b0e921aec35c87bb0f5a119c6248c9c819b02e414d8f411e1a03347e94141851e00140ee8075002616dc2fd86d50d164344102820305ae089c116822f045248541ef83e507c645c41c38467073602f41c081410c5a48048f585c30bea075435d82fd0e2206fc4008285214231fc0c880d118a5050600985b71d12407c6998d350172109c0a08587224e151c37d8741055e074a213c0130b6e437a1c0c0130b6e0f7c1c3839b22e2119c8d4844f08a212741dc84271e810a3e0ee825100ea004c2db8007051e082410981c1037a07543e48be300660e048d48e890c5a171414d86b31d190e061c0829b0c5a17143598e5a97c72f8c8d48ee90c5a171414d86b31dd52f8e75f829b0c5a17143598ec28f93045c01a8039070218b42e2916b0d6638d2147c0750026001c0ee8251040648541f2828f0f9200cc5f191a91d1247ac32a8e6505363a325f1c3810caa39948f5829b1cb51f26101921504a201d43e48ee923d61954732829b1dd51f2600985b707be0e1c1cd917108ce09448d4844f08a23afc1dc8426851f0774101822d006a0a3a2a8c71122d2448a29cc49d089d124e7c280171c1d109e31685c30d1a18121c0ce310072395a147c1dd040648541f290d104a201d401c83811c5e38c47168be3071a0a3a1c0c3e500723364717428f83ba483c29c849319c109461ff823104570e0410141dd80ea004c128828f040a084c03a822b003e15440ee83b7074603040038ccf1aa600cc689428f84a208ac2a881dd00ea109c3e4828f018209b40038d551b2600cc7388c0783d60742147c207044e3334060828f1aaa3b72147c5b10ca6001c0198c07181239c4802828f050607ac666907920ad364e6c980171d61355600a801d1b71094603a822b0b7215440ee83b7074609446aa821307ca0efc08e804e9aab0edc1d18ccf0042344c8458d53803635ea689c01b1b25333e6e68d1284a3112436a8251199e3f1c72c80c1004241f47604ccfa2961e5c667425184260f941de8251077d333e71980211cf92fce24091708f93084c10244278b62333a128c555040617e42fb853104a2109c280863712221f221d1c5b1210e2dd41d5856d0f760e1c22b847b086a0fbc83e8422845701d40098d53040e08141048213044e40a42a881dd0ca601d42db8bf303820efc14284e50456074c060826d074508ae060846308ce12048f4902f1d2a08ac83e8ef49aa740a45f98d529a030efc2729085092234026a9c3bf09ca01d42db82d703ba354c1018209038203041d1c65308c63e9423d84810922484437d871d0745354e1de83bf0aaa139431a82d70aa207740ff831d21a217e42fb87030a620bf431986fb0e3a030432984631f4a12042488d530d291e7e17385010f961e7a5f9d0290aa2077403a83df07ca47b48f59171040612041138e951aae3554060906320fa40bc1158bf2a05301d40099028a0c7073c0e981e9211d40a68319028a0f3096c0de502980ea16dc2a88d451a8e07743298203040e082410982d7037a070474982cb01820a0c83e8ef1211e007c814506380ea16dc2a88d451a8e07741139063040a082410981bd03823a4c16580c120fa3bc41159029212e074a831c22700ea15446a28d4703ba194c16b81ff20c63f440608e6505060a64003828f1e5e425c814822b1de200cc83c8e92a12f073c847c1e720ad418e2a881dd0a3a02fc8a587971f4a3bc4749849104560f948429028a0b716dc10481c1050a0f7c2f8917108ce19a282bc0c11baa438a811c5b70ca612043dd83a9074e43a4608867f08ba1c4c87f500f8a3a02fc7d245518aa207727d1c20923dd333e7d18204973b452c3cb8e2c8ebf16d40608cce8aa3178c32990db00e902ae84780ab03f50bd60c3809483bb01d417a81dd0ebe2e7482b900f0aa1404e188825b06d9403e2d881eb0406082410981bd00163a2a5cec75f03ba154403a875f03ba0bd41018e11173a006c81e4b9da3da0ef41f882131d16002c10485b703820e642488b9d0536416a805c0192003008c6da4fef87323d0e1ca8cab89a612d2601c7010df215049084c01980630041b64ca9995632a41b641dd85ea1d7c03a80130b6e07748d48023040608240de81d503920a948aa8f4283bb01d40ee85b1002611d46898203041206f40f58f5c9a2716c46898d15202e07ac66681bd037e074412d8311058a47920eed1d503b93f7e35985c89ecb191c33d86fe9d8f1acc3324e618426080a6eac6550526477217ac2f51cc11bf6133863e85eb01d41138dd5199a0bd437e8ec7004e33347aec0251ec93b1e6e69016999f0a6c66746fd9baa0bd42f180750b62089c00986fd093243d41f891f70c4a425c10481bd0baa47ca37ec0752352178c1138ccd1a6e01d47d986670dfa3b5a6eac2f51baa39863af82f51cc1399e38785310f59399600985b7199d398e00c8df69cc340f40128f869bab1d7c8ea81dd004e37360118f709a77008c6d84d398032371269bc023004e00646d84cd980260f7c8b88467089e126424e8ea885eb01d423a82f499a710e41ca4ccd83d6) (ReplayFast.packedGroup 6 0x251c2288b309db31b542ca858d0a421dec6624ec38b3e16541c483831d8300341f74cc5877e34b25c6c7530ea2167c2ca858d171a2d545be8527212a0fba58fca7101ba0e6c3a9875107be17c458f8a77217a0e1a5c9c71f1aad2c7e2dc839b01ba0f7c53885f10b822b3e3a98387217a15f44ec4a7f84da2b3a4c1c983161529c606e85b907362c2c1cd898386d20d940fe86b907be17ca06ec0dd130616ec31685ed0e0a29fc36b8b1f0daa1d442ca858d06d20d7c8a7821d14e21dec2904a7f8ea21d341b4835f14fe08748a78b1f89de355a4c1c0dd0b761b541cd85b90ea21d3c2ca858d0b7e2c7c31685ef130633142908b9309ee2e5469e4cc588ce1dec3318d57172b1d4c3a683bd077e0fc45818b3d0c4d2c7e2dc85f912930f7c2bec257070d13be66284c18ea61d341018b1f078110be0d5821c81bb2e9c2dd842f0daa0e6c2dc87510e9a1d0c2cf85950b1a3b042f687090e161c142f5857d1a5a037453f80610ef6260c1f78d230a42119c0208069172a252427d84ef02ae113c86a84c10f9d3b062dd839b0b7216fc4c184670cc634b412b838707be17e48a7820f1995095e1b4836504ad15f636a87510b2a163436b85ed0e0a34b43bd8d230a4229c485e857d07113afe2cd858d0ca6193425a4eb99a0609cc6b24eb18e9e1d345cd45bf87361d443a78b0b0b7e16ec50c4e89841a451a738cbd1002e320a734ccff192139962ca858d08aa1482508d1571a85283e37c86f705e2148a4f9c6b31a59039e4f980e7160628424eec7530e9e27742de8a7893e71d4c3a8874f141e2c0c36b8b1d164216f44f94a0f8e9e2db472d85bd141e1b644f84e5b8ea21d3c5c986d9162d39662cd858d018212d272bc35f06ae457257ec59b0b1a12d257dcb030e9e1d3457e86d715f538d620b8021185538ce3a9874d06d20d5c1218241082e1882553c653154d38be2088e2e9c631d4c3a6840f0c4138be618801d190d38b661a80211a2d37a60e78d049b9b1dc467a4d938cc206a2541c7510e9e2a0a6b5c1d503b2073c67a49e187fe27826aacd2707fe30b26a9c207142e0f0269dcb03040d2cfe3a9874f167d06ce00181b3050134e68b487ce9a6700e409d805d0119344e3598d5699ff005c5f04b5f87be1ae255bcab70ea61d443a68b5e99fb008c67c4ce198f6008c6784cd78bfa2ae2662cb030409260e1b483650f7607f2455c8ab01f6260a544ca890ea61d3466b8a90955f1a946624aad86d20d9488d4a83955a2abc32e8a8299b3350438f8d4299af17f45464ccf9aa21c7c6a64cc58b36163432b84b4994f00e40c34c9d846208b46104083810630f2511c7530e9a288a640c22d0405314e10691809893139416b86fa957f1acc68d4ab7942e1d4c3a8874d156e17f455f4a9d8bfa2a7254cc1cf19f9288e54a8a2314592a5650b87530e9a296c2ff8a5e8fc31d4c3a687e1142e2a542fe8a9897e708340d24be3998e335c66d89df845a277a5cec61f0e8124c616486d0869706543e987d10eb2469c053834b021d22e629e85268f93195405c829905011ae600983868c770c5c11044938b4a0ebc1cb84d50bb107be0f781d087eb26a408c8930848b0914123825d03a10e8e31685f68157033432981dd00ea02ac11583f907fe0e8c00985b70406081c104821305ae06f40ea84931dae422c73443a383ba01d400980cd0bf60edc1d180ab00ea004c2db80cd0ca6080c103820905ae06f40ea83f50927420c0e443f581560774101821304560ffc03a80cd0ca6124c89e8edb211639ba15ac6530a3a02fc23140ab856a0774118822d019a02ac1fc8ed7018241f47348213243502ae03a81dd019a194c15a80ab045208c4117822d002616dc2fd83b707820ef427283df07ca0f8c1f09171070e2fcc5ce846708ee11ec24183b107ea416c10290d105ae18ec0df81c103e204448d686fb0e3a18142f586690cc60bdc15e86b5028222e40c987ad0aa613cc87a8fb28c770a1490886690df617ac1fec71d0c090fd680c801b1bdd02ae118822d044e004c2db8493077a48541f883f90412084c76b81bd038239a416580aa856b0edc03a80cd03ba17ec00983a3046208b411385b70ca61b5424983bd242a0efc1f883fd07ea180450b8209042617cc0de81c10a620754165863b0d720ad43af80ab1cdd1d7e35985c4856b17cc3a3902b056a33fc90085c50ffe132c3eb46b98026194c3af463b8d16307c76d90230b8a1acc76f449380260f7c1f28bf3092618ec102905b23da40aa31dc01307be45c42338bf305ae0304802907d050a39bc8f48e7289273b7c8f58eda88eb0254047825f84be02d2213c0191a75093613781b88323089c0e981cf054a075431d824d077905062b9841e8243320c640836c819b01d400985b703ba03340908141041206f40f580bd03220e068058f61051f005c6f44191a35211d41058fb30036370a0a0c0130b6e080c113822d242a33341ef9171070e119c1d58cc52416113a090c0cd03ba094403a80130b6e001c09081410412084c0de81eb0322402c73680331db106468d484750322082e0138d388323394c0198eb88283004c00381210b6e080c113822d242a33341ef838707360eac662920b2352485c7d9412184a2004c2db8035007204841048213037a07ac71680191ad504861018227045a485466683e51c59)) (q (ReplayFast.packedGroup 6 0x166c06e83f3071e003435e879d108e1d343a986210bc6189c113894700420fdc61e49478e9a1d4c31085e30c4e089c11f83f7144d1e761c780dd0b720fc457a800d0b3e166c3ce46bd871e00342dc859f0b361af4423c3df0f3b0ed41c346bd87e603743a9874d0d7a18842f18b951a3d1af686680dc871f0fcc1c780dd0156167c2ca83ef0d7a0fc41de87278ea61d341f28727181e178c4a386228d7b1d4c3a686210bc61af450e872789de47b450846bd8b72167c2cd83b50e4d0fde69d83be87e70e3c06e80ab0b3e16542c6841f0f3a0fbc1f989df07ca2ff21f9c5b90ea6167c2cd83f3076a211a1f9c36906be08843a8874f0e86302456a8ba9077a084c03083f307ee295c35e8a548f3b167c2c6841f071e037405585b90ea6166c00683b5070e0f7c3ce884717991af6382870d0d661af48bd87288f3b1d4c3a78b631a2a2cdc3ce8b2c93bf1d4c3a78b631a2a2d5c5a0879d8e0a285c89e9150871f16e42cf859b076a0e3c06e879d07be0f941c3800d18151e763ce8d16908f18b41fc8b2c8f3b1d4c3a683bd07e20fe46ab8b950c42178c6b247278ea61d443a7836906be2c9c5958b290f3a19742de8a470e4e2b1a3f0c2210066002c844438f8ef60e3a3cec7530e9e2c9c2f68b2a8d772fb4260c01717650e3e3a8864b0e9a166c2c69069071e192c3a8874f0cfe119c107914f19923394668839d8932113a1c7c64b0ef61d443a7867f08ce037405587530e9a0e742778203040a130411382d709ca189c37d83f11a3e0e3c35d89e4873b02ac2cf858d083e1e7469e820505ae1d443a7867f08ce1d342d585e9073a11423cec5b90b3e166c1018227076a1f82393c42f13ed06463bd8d2c81bb342c0128c7a81571d4c3a6859f0b1a02ac06e81910bc6188c310822707e210848c1884715c5064605581910b3e163420f879d01ba1c9c55b82270ea61d443a7862d1732260e89e85f104051e760558d15073e2f52393cd0b073e2f2234cc6550e9e1d342ca858d141d037639380ab8736037405586990f3a34c234ccd3107be313450e442d8ea21d3421640ab87361a643a9874d0bc6188c1cb8491215a0fc411380ab0b83211c2e08d228d33260c34c839b231e0ef41ef8c4d15a9260e34c80ab03220e6c1cb84910c5a463c89085c5044e07540e789df19ea20144c149df83aa089c4ef498399360ef41f288c717f51a661cd81911a56463c31691210b8a089c11681d5039e33c2055c65321b206441cd89830156077469540ab8c5a463c1cb91210b8a124411381d50d32073c0e280ab19e1260e32990d90f02260c3168d5a9307194c3c08191073617142d581d50bc6356c8c79121044e08b46f449498eb630c24a3c227108f1d3c3a6820718920f022e0c74f0e9a081c6248452873b139437d41918b8206441ce898301ba2de4272874f0e9a1bec42389470f020bc41398c9b09f233d24a3c2f104e634148a786b31d71211e67882f104e517061ce839b072a03742dd81910b720da41b281f50b821d4c1af821d13b206541ce839b06ae211c121820f17c5211e3a9874d06d20d5c20e85e30482188a0cac36906ca0d7c1ab820f19cd06461ce85bb0062260c2ab84cb0b8203741cd85b90ea61d0c2cf858d06d20d941af8395032207f410e85bf039e27642988305234228444238041032a10c412987cf0b0a1f5c8b4875d101a1c4405286b300ee1ca42fd842283230e741cd839507e203742cf858d03222524211861d0b5629fc6988f1d0c9a251a53fc39b16be0ef24a4c191044e0e741cd839507e2037420e89491a6208ac6af49498e9e260c272874d0df60b5c59e8191873a0e6c1ca859f0b1a25242118013032125261ce81cf07360e541f880dd0b721d4c3a686230bc634c44a483bc83230e740e9839b072a0fc41cb898309ca03743a7874d083a064437d877114e30da41af8e5904da001c0e086a5806608820c8c7431a622eb42f48d5f0b5608ac35281911ad12846107821317ed28162ca835f006600e40b2457d8b3e163430e808b08450e763a8874d0b3616341ce87270c9a1aa42be877b096515f6393874d073a19343a886a90b361634259839d0e4e19344c184e5140a15f488a4a059a2e0094645457d873a1d343a887270c9a1aa422b857d18ee005c5e2457d8b3e1634393874d0e9e260c272839d0c9a1bdc2f1841f0b8216ec1cd85b9073e2f243a9874f06d20d7c508857d07722d94502865d0be22b342178a5a9423167c2ca83df07de008423489f3a0fa30c2393c0dd1a3e0e7c5f046bb8ef628421cec5bb006203741cd839d1ad23b0c359868d08ce35943bd844f1a850e7632a839c8c6b2afc68b439d8e9e260c272874d0dee27cc359839d1a2e342c8a78074873b178c4f9839f073a16ec35d898309960e6c31a8bc90d7201d231ac0310aae1d0c1ef8a71174e34ac2f986350bee1c9c29883050f5929c61de83f917a927ce85b8d1a930716ec1cd85b9130617042dd839b0b7227cc1ef85f1159d27ce1df80dd1a6216ec1cd8ec308ce27cc696877b08a2348a4f9c4670ea21d34359865d1a5e193435586a9092227cc2268d2293e71d4c3a7874d08aa29fc37d457d8ea615f44ff494793e634ba06ec39b0daa03740188a710dae1c1458f8b8d1d863b6466284670ef6251c248844d077e348a4a3c0310ea61d443a68b7b0d1a) (ReplayFast.packedGroup 6 0x62435484910b4a0f7c592851f8daa1d3c1b4835f06ae0f6c01e803705e608845408b0315250626091818907961c7c2d98d610e0a16bc24bcd4d0c5a17d21e5c0310bd600ba0c4c1890e3e0aa62d785b3045f00c4017862d171506261d18d4d0bf216b43828d608247169c2d2874f0e9a048c37b822f0bf616341b4835f06ae00f401d8037197e06241798c3d048e303c11082310426255450f811f144908be1ed83df0b6e06541d185af1aa1048e154867d09ca05a42d385a50e9e1d342ca858d0a4a1be428f812319ea0b5c0b4836906ca0d7c1ab8207040a089c1188213041e30ac6008cd10076002c0e98279000d048e16b88f5024616d42298205093a083c637412385ae17ec2d78123195e0f2c65b918d0ebe170c0ea839b0e9e1d443a98b9908a642742488ad104da279a091c453040e114410281250246127424b8231045e14dc1088213041e06043c390d502b211bc2db8ce291eb32ec47a8d610b5e35343168031024a048c2288205065a158c237846d0422084c396911102b123d62da8b7f19c90aa633e84e502d20aa46a18d6908a61274648467d89ca05a42d387510e9a1aa4248867d08a6350a33ec7510e9a169c35481690b4a166c2c683570a3e0aa425981870ee238cc639801d1842104424fc03b01290aa62d385a50e9e1d3454b41b7893a114a0d8c1170e9a16542c6835f06ae1b5427d82e50a4a0bcc58d89ed16d905a647a81b7055206c44f685a5154e0aa40d8849f15b60d5c1af82f30cfa05a44ef874d06d200bc2f585ed0e0a018452283c3043a088403485b501ca32da24fc1b10b4a2a9c0db89df0f02104424f89eb8462081a0d8c5a5154e0d5c1af82f30cfa06dc2fd89df0b4e1d3c3a6836906ca40148a989eb0f0210441598247093e073c11881b1043a0a2c5168a2b0db232440b58cbe93d7169c2d28aa706ae0d7c1799005050a06dc154862d15b60b9465785b1051606a464a42a98cfa277c2d28aa706be0d5c47a82f305520f0c4f589f714420b9463580251941288647a85a5154e2b6c4fbc5a5154e0d5c1af82f3006206dc2fd89df06d21e042088247093e08c459f8bb893d71d4c3a7836906be2c7458085f11482251e2db821c85530aa4060894685531694553835706be23d41798031036e17ec4ef875306d21e042088247093e08c459f8a8d05522ac24a3c5a708c616940db85fb13be167c2c6842500760dec1ed467d8b4a16341ab867d128e27dc4f585a5154e23d43a9874f13920d7c1ab82f3197e1b644cb49f78cfa06dc2fd85a5154e1d3c1b4835f13ee23d465f83cb0b5a16c465b821d192a1c14107896493ef16942c6835713d7062c0c389eb157d251e33e81b70bf6277c2c68357006200bc2f5806107860f1c4a3818b030e27ae1bf914a928f00c401785eb00c217b43a6836906be259c10e822100d216c41e580bf027919f62d28aa70b4e1d342c6836906be0d5c08b818705e6251c018802f0bda19f44b349478b4a2a9c1ab835f022e0bcc2c68187036e1d4c3a7894713d627244cb86d915b527ae2ff8aab15b5251e2d28aa706ae0d7c08b82f30b1a061c0db85fb13be0da43c08411048e127c118896b05ca2ee247ac5a515122afa24fcc3d18721c7c018802f0c5a1c1461685ad186906de4ef849f14fe06dc208841713d519f610e81b52009127e03b81b7836e277c51083d10b4a289c55f80c1000e16541b4835f0012002c1b58163043a01c20dbc9df14420f442d28a27157e2a9c2d3859b0b1a0d941af8357093e0bcc4a3840f11ea2b1c06090050972118485080070cfa06dc15148f586d20d7c2cf8077016216540b2801d06d20d7c1108bed042623d24a3c36906be08841ab82f30b1a061c6438cb315ae05ac4b68956893f16945138abf13be2a9c2cd858d06d20d7c1ab82f30442251c4fb8417081e30646128c3d17ca12e4172849f042628f24fbc35f06ae0bcc6af8d5b12da27da4a3c36906be08842d28aa706ae289c55f82f30ea61d3c3a68ac70ee238cc3118ad7128d28862d28a27157e277c55385a70b3616341af835707b6001401d846505e628842079199154612e2510c58d06ae061c6438cb3186205ac5104abf807a146c1ed4a898b4e277c1e180bf06f6118a513c9df0b4a1d4c2cf8a2715122afc03b8aa322252b1e3a9874d0ee238cc311896c957f277c53f8a89144e27ac2d289df082e4664551c7711c652a26513858d13be0f0c2d3859b097203d253fcc87082e3052523c99312fe03f44484a2793be16947188e2e9443357c3a7874d12da26544cd8a0f8dae26724efc5a5154e0d7c1ab87db05e616341ab85a50fb6061c8568aa70b4e167c1b4836506be16dc2d98933044a2844060900505460044003803b048e02c44ef8a2312d9281e02f80b485170654172828a93ef41cc3a8874f0b6a16c46ab8aa31a8d27ae0128d1493cb27ac54449df92ae288c50f884900f630c24a3ca41148617ac51d4933806e0fac1ec48698bde2bda423c21d00d51d8e8358cc884531d4c3a7859f0b1a0da41af83570846091c55b862d00622d945528a070452327457a8b4107c20f8c1f285f1144608740598869014a1d8c0e7916903562b3432e83010e211e761b4835f044224cc50582130462302235ec36906be08841ff8ad7109601fc51043f79ab61e0469e43f38e1e1eb21c7c5b90b3e))) (q (q (ReplayFast.packedGroup 6 0x16cc2df43a188560e8209bc59f024616343a7875307760dfc5b2842301ba16dc0c485b300ee048c3a9874f06d20d7c2df8b57026e01041f282251996085453c413780ee1d3c3a98a150ea22e6401785af026e0dd41c88b73170625543468ce503be2f7209bc5af005e169c2d2874f0e9a2c2c1cb8c05199e41f409b86f68b7f048c3a9874f0b3e16541f7837106f601042d78b0b12aa2dca1ddc0dd0b6e048c3a987510b5e16cc1dd85bf1996349c69687051a621d6c69786b30f7a284a3adc74d0e9e16942d386f709ca048c3a886a90f0212442298d228b7f0eec01885b306fe03740c485bf0ec61d6c6b247638e3e1b5c6b087810f0e34fa2dfc18906fe16bc2d985bf0e0a1d6c2db8ce9032a47145f0475b8e9a1d3c2d385a5173516fe6a487051aa21d343a785a50b4e1be416b86f709ca354a1ddc5b30b5e0dfc09181890b4e16943a7874d0c5a17ac6938d490e0a354437b84e507750dfe06e818907e2279c2df837f06e20e522dfc9e70b6616bc3b183f101ba16dc3ad8399072a0dc41ba89d913c604dc83e89f31a9230141f285be93c7169c2d287530e9e1d341b4835f0dee278c1dc85f1043a29ba4f1c0310ea616fc4f18b4e93e71d4c3d9907d08b628441f28a5293b31d4c4ff85f10f6627623adc9e70b6616bc0c4876307fe0fc406e85b70ea61d4460e8c2d186a0e541ba875b176d279e2d985af03121d8c1ff8a1707e203742db87530e9e0da41ab802f0a3e17f450a8399072a0dc41bc837516ae2dcc1f283b9171e255409b800708b600cc123445b97ee077c5d941378246169c2d2874f0e9a16542c6845b16fa148c09b86f892ab1d3c3a88753173230b46a48c0520fa197c8d18ad2928f061c04748cda2161f423b1c1890b6e048c3a9874f19961d8c01785fd142a1ef609185af1a4e077c5e44763824616dc66583f101ba06243a987510b5e16cc6938d2d0c5a0e541ba8bc90eb7077c5048a1286ff17f45b540dd8b6e048c0c485a70b4a1d3c3a680dd0df20b5c1bf8a170c12083c100460999960fe4664437f8b6e0d7c1b4821d0246167c2c6841f03121d4c3a7837f14ba2d94316895486ff16dc1af8369043a048c2cf858d083e06241bf85f1119a0dc42d789f90f790dfe3a6874f0b4a169c06e86f709ca16dc1af8369043a048c2cf858d083e06243a98a5b0c5a16bc59940dd82460dfc06e45cf8ea61d3c2e7437f8b6e06241bf8a1707f21d8a2e7c02f0bfa29e21bfc5b706be0da410e81230b3e163420f81890b9e2a5485981950be21c14466837f06e20dec4fc91088b9f08ac0c4c5b7031116fe3a9875116aa196c5a342a98ea61d443a78b57140216f45ad418999b6083c2d781891ab6336c1548d5f1a8e048c69585950b1a26ac07384e50a422df43c08d1521720efc4f98ad485531d342d385a50e9e1be40d0c2d716fd06262d78d470ea61d441b4835f0b6e16cc6ab86b3031206842f885eb043a29da0d0c5af1a8e16dc66d85b31aae1acc3a8874f14323b1c0d087b314f906262d78d470b66355c35987510e9e06241b882a91abe1c142df8b3a8553048c69585a70b4a1d3c3a691fd0ded06262d78d470b66355c35985b70ea61d443a7836906be2d6c5aa85ed043a2952091c12306d20d7c4a34169973e3442091c1230b4a182471881891ab605a42d785b31a26351a0b4c6090312173c15481690ea2166c2c684b514d1062630482a90246169471887530ea21d3c0c48a7d14ee17ac52a85b70b660dec66d8d571b2629820c4c5a50c1238c409181890b5e351a0c4c1890b4a182471881230b9e0aa42db85b31aae113c2dc836906ca196c4ee877103e90aa609185a51c620aa22e7c1230b4a182471882a90b4a182471881230922169c3a687510d52356c1cc874f0b9e1a341e5806107861bdc53a82051606357a2e7c5a50c1238c41b483570922048c3a883990822091c6188397073628a43ad81cf03aa173c2e48d468c1318242d287530e9a048c68a8623044e080c10785b7199118260b48b85024616943a9874d13ce188c0b486090b3616342588a0d0552299c2f58a4f0b5e1d44534875314ce351c1b885bb1491279e0c481690b4e23d48c989e70932083c2db8ce493cf18248c985ed0ea616342cd81690b4e169447a84b10be22d2c018874f0e9a279c310841707861bdc5bd80210dae30f24f3c12313bf0fac56b4609824605a42d287530e9a18244f389df0c45279e5c2874f0b3616342588a0d14d5277e304919292ab16bc3de48f58ea21d342cd858d20d118262d2859506be16dc508803707d600341ed8073000e04ac2f9c0b902c50aa610785b719b506260b485a5024634f47188d0f0e9a1d4c71a86208247048c0b48189041e16dc66841238b4a062430482a90c5a17cc1ef81230b6e284401b83db09ca1e1a091c5b7055218b409180310e3e19f40c4460982460aa431680310e3e062438286091ac216d433ec20f19c9182631680310dae1e1a154c5af0551147e01787530e9e335c55442a982460da41b2835f06ae0aa432c822f0e3e35343b88cfd02410aa60c48d490b6a1ef20c4c123055205a409181890daa16942ca858d0b5e34d431685f70bea0f7c382851f1a7e14942da803d19a20f641f88609034a089c6b54189831219f409187870dae17e23c3c5a70e9a1d4484f86a88cfb048c2d3874d0ea2) (ReplayFast.packedGroup 6 0x13e41b78b708c1306441e580890b36163434584b5222d11362ca81170b1a148c01780d503221d3422684f909df3504215864d1a8511364a188c10586133c3f6442b8112040401880d501ba350c69a90d90c5a34f2030c3cb00c10e3e3a9874f071e294453985eb14dd0e3e10487530e9e419c21540d581aa040404442a9802606f2144c0dd0ea21d3c3b7411581ba119c51c916d181611bc5f440d59ce2064408a84f709ca2c0c06e80ab0daa1d3c1b48365040e0814113820901aa003414480e715f607542e381fd03f607040e985ef240221a45ca836f1a7a0304138846281ab39c408a859f0b2a0fbc06e82a906d20d7c11083651422004c0de81fb01aa0da41af822101ba28440e081910772167c2ca83ef1606139436a87510e9e1b5c2268e5704da09d41c7800703a616ac2be8b68889b1d4c3a7886916390e3e1b4835f0442037450881c10daa395c1368275000e1dc40e985ab0b8215f43478ae485530da41af82211606139406e87510e9e0d940308a9f0dae0aa45ad8a5704ae07f40fd81c10ee209b42e0868f15c10a261af83571cae44ba08ac1150daa02240c885950b1a148422683c107e20e64732845907be03741c58013001a16ac50884ef0bd10456226828905ae0452144c369089a0f7c144835f04421d3c5b6868901a90a2606e844d07be0e3c73886d50b2a0d7c006838b09061824073879702c60a2488c859b0b2a030488f460986be0d5c3cb82f2889b0efc0c8438f81ba0f7c738819107ca0e3c233838b0026003412b90bd08b628444eb438f83220da41b2835f06ae0f941c78c01022a0da41b2835f06ae0b944638ca8871f064404491b90899045610285f10dbd0226832859f0b1a182420f84210112178c8c189f6811302244f987510ea603741c785db03aa342457981a519d1022647a89f301ba1d4c3a8838f0bb2167c2c686090842107c1f881910b2a0da41af86d501122bcc8c1823f0ec6087483e85a907de045401c8007011a0ddc008816706be0da410e80dd0ea61d3c2cd858d129a04d41de8771198212e45a28a6b0bd6299a4a6cb97028504562cf859507de1b540c8874f0b1a0d7c1ab82f30a4e03545658ac11501022647a838f0b3e1634304842103220da41af894d20fa004c00382210112022c01c811491eb23d44aa49f7832217ec06e85e30b5619340ee8d0491eb167c2c686090842107c8c185e315b6167c2c68609083e10848c185e31cae2df42d480c10b36163425988f513ed27ce1c7860913e62554579859f0b1a107c21091830bc6395c5be81950ee2030472c89f7968a2c424f9c38f0b3e1634304842113e629340f0894c93e72bcc83e8a10871f03741c78a1a93cf06441f2907d1809182606e838f143618244aacadd19d9253606e87530ea2176c1b4836503e5182606e87530ea2176c3a68af30c12189c85685e3047e072c8d28a11032a00341078191129a092c5b38cd10f2e32524a6ccc907f63072304c35f06d22bcc10e80dd0ea61d442ed894d12aa18241079213144525565e68d14929b03743a9875115e6176c0ea894d17b2336a4a6c19115e60d7c1b4821d0e9e1d341de83c109ca253416b8b030df6065454a8202929b081c10285f1216525264a689e901f622723c3c7530e9e2aa41de85eb1549187664e89488b83084c606419181ba33840c8838f1a4e1d4c3a88af31996176c0ea8bd883232f240c88d2d0ef6040469380dd015633843b8864b229e34bc66581df0c3a17220c8c1911a560404693862d01ba02ac67085c30d661e1a0c8cce10b82073c0ea81911a4e2bcc5ec8cca83231d4c3a685c10c46037405585a919c2073c0ea85c9032218743c3c7711a5d187669180dd0ea21d3c3598d2d0cfe119c4f9844e83231e0469786b30321170667080dd044e08fc2e085ab21b218741cc89e71a5e1e1c69182070b1a0d5c0c58d31185225546938ce101ba1d443a782d72102072c1b580e71cca19fc69686b30e0a21fc5b4807d13991e1e2cd858d089212d22e0c2270ea61d342d4862107e2279c69787870ca6348c2e089f3893a31ea3c3c7871a61279e3b88ce093c703744ecc64d21b1255667080dd0ea61d442ed8af30396332c492c20f234921963a9874d233d1ef63a8874d14f51d8e83e90aa87771d4c3a7803115721b5c5584123963204644a040dd82460eec06e874d0b4a1d4c3a785a70ec61be46988623044e1e1e103820305ca084c1078ca517fe2a8466547638e9a169416b875301ba1d6e59e8622877716943a9874d01ba18841f88af50b6e16943a6875301ba18841f885a70c46089c75883bb032a080a2dfc0bb219d0eee3a685a50ea6037431083f116ce16dc1dd85bf192a083c277472783122d52344c5ef150116fe1af83690b6e087400685a50ea61d3406e86230c42468489c44cb82362562215c7530e9e24921ddc3bb0b5e1d342d2875301ba18841f883e50e4e30121ddc74d0b4a1d4c8e680dc8743167c2c6836906ae108c1238a2281bb16bc06e437f94a60b062fe83bc81bb16dc06e41898ea21d3c5ad85ed14a9037643280dc826f13e422840dd81ba06241dd802f0bfe0dfc11580dd031218b409185af1a4d03761dd837f01ba0e342db81230b4e1d4c3a8874f0e9a167c2c68b9916ca285421182c100ee04dc34586a907222cdc58584cb0d861fbc34483a116ae)) (q (ReplayFast.packedGroup 6 0x1aa41f885f309f2182606f83bc8be706440668d40816302c41fbc0d5181e064450e85950b1a149c65f859f07de0da41af835704420bcc1c782130452047c51d408380b20354019808302522b9a114c8d112be04744ab412981ba2b7a041c033006a06440448083025a04a41fb412d810609cc044859f0b1a108c1cc859b089212d43b8801d1841020e2cf858d084603540418190825302242cf80330b1a108c1cc836906ae091c01a80dd0ea21d3c3a682730252191c33f8681025a04bc37d914f04da2ab2097c5950b1a1154291412d86d20d5c123859f0b1a108c0c880dd0ea61d442ed81cf19f2308464e89e0825300cc1b48357048e167c2c68423006a032c02a81910252016c3d9812d025e1fec2ff8786825f06441148c2115e630b2096c1910ea6285c1ff85fd09da30644b98907077204646a9412986d20d5c123859f0b1a108c0448191144604a41ff8c2b02021e04028412986d20d5c123859f0b1a108c0c88a0b216617c41de4059811203742cf85950b1a0d7c0ac8129140a04b4861812f00b2058c291865321b2108c1cc845522d913be50b907b09d911360c883f7011104b650280cb00aa064404480dd0e9e1d342ca836906be0d5c37d812d02c6059402c80570caa0e3c86c8247085613e422683b909da0fde0ee83f689db1d4c50b8a9c889b167c2c68423000a13b40b5844d12b513b68678c2a889b1d3c0b587fb0bda26c2215c36906ae091c2cf858d0846064460c8cb307fe08c45058a22825305643a7874d02561bec003859506be04a42f9412b8b2a16341af80070256058c05d8522860b001c08b859506be17ca0bdd0d719e9056606a8cfe816303540c8859f0b2a0da41af8035007208841f780b1143a303c61e81278426256442580e980fa0ef2071c59506be004400681668197038c2c68357030e062c01c80890202032c098800720fa42f412b8013142205e43a78a5713ba279a065c58d06ae061c0c580390eae038c2c68357031603542cd83650222319c0658089020203546a887530e9e0da41b288c50b7a18b44508d5f03f608fc43240e38b1a0d5c0c3818b00721d4c0748305060e466c0ac800701c605e485e88f70bd623ea074c58d06ae061c0c58039011203743a8874f0b360d94093919b000e05e40ac80e302f6191c340867f01d204443a9859f06d2040485e800d04ae004c05a8a1111de208447d88b5110905ee06a808903220374080800d13ea354450e80ab124d038e2c683570316061c01c80070b2a0d7c071907d02cd05660ac858d06ae062c8cd81870072001c008801306ca0d7c151910682f3167c2ca907d07dd056606a8d650cba196c2c68357030e062c01c919b000e0354068801118cd049e1ab836906ca0d7c8798126828f08840e04127824e004c2c68357030e062c01c919b000d04c63a7874d026604c437d41278b1a0d5c0c3818b00724674093859f0b2a0fbc29d811700aa03540c8836906be08940a387110fea1ffc3cd875502aa055c1f2815905e2284451d832105cd05660c883e501aa33a410a80cb1145051e3a9836506be196432e82a3028e28c42f88ac8828f17ac2f68a2e824f051c09390a100224492093c59f0b2a0fbc06e916c8197040c5f040558b1a0d5c0178b590196062c0c38127060e0152093c59f0b2a01841f7817700ee00340208031005e17b406a81910e9e1d343a1812700d2222c0ac842b0326133c0998131017e10cc3b58a0312861bec0bd875d1a8613b42c241278e9a23fc093907c80ab167c2ca806107de05dc08b8077001a0104017803101aa02240a3853b02ae1dfc3aa87590ffe280c38886590cb605e4032808517ea01520bcc74d0b3616543d2886e82ef167c2ca806101b60fba0acd17911fd034e29d81588197167c2ca806107de0104018802f0bda03543a6874301a61134065889b111622940c783070a76055c032877f0eaa435440e87590ffe09642198a030e2205dc0bc834d0d7e1f3a065c01d019510ae47f8065106d05ee29d853512560dbc49c40cb889a034c2cf859500c20fbc0208031005e17b43a680cb12ce23b403283070a76211406bc15714061d643bf40cb899e0b0c0c9859f0b2a01841f78041006200bc3a180f901f6032c02a805b00ca035c12c843314061d943ac910b02f61a6c360417b8e1e1c343d4817b0fa5035e26782c30b3e165403083ef001a010401780890e9a21cc41b8aaf060e14ec00381571cb21df4345878122161b04215865b089d01562cf859500c20fbc0068041006200bc2f680d50e9a166c47f8a6d060e14ec0ab877f0eaa1d643ff8a030e22214c32c865b0cba01545328a33000e115c06b848e889b167c2ca806107de0104018802f0bda022406e87510e9e1d3402c806900c6259c452885301f203ec3b580cb14da292c557839106de19fc52f808f14ca01f432d8c3481a7167c2ca806107de00340208031005e17b43a6874306be045c226816300b242c40318967114a214c003818f02d605b416182591406034c3b48a3306020d32226c03101aa0374226877b09de1824359862d1aca355c32990d88c1313bc0448191022e0404018802f0bda0f2c06a8d5104e6340467c44ef81121e0422481010062035406e8d691a9a194c31690d907ed113608b802f01aa16542c685230c12113432d84ef03220184044874d236e) (q (ReplayFast.packedGroup 6 0x2143a980830bd62e041b4835f0be229dc110821d001606441f183e507c20f2c06a87430206041c1fa89c70ac60cb418287d70b0a1a2c40687831cb21cbc3ea800704ae28144a243f582b21d4402a8753010617ac1b4835f0be229dc1d0c13104410c162b1832d226d021e3a987510e9e0c12042c08307be015406a819101ba1d4c3a8874f0b360d94042849d010e28746a1800d21c22f841c5848318ce040c182c8c30bd62322043c0850322021c0664117865a1cba043c083011212441cc805501ba1d443a7859f0b1a0da41af865321b2108c08b85eb0bde021c53e4117810601543a987510e9e0da41af8b990be229dc043c0c120fa0882042c49100aa035404487530ea2166c1b280850986125404387811ad204040958d4d21c218b446140879a8604bc6a0408581aa124408b80890732020c1e5855b03220f8c1f283e100aa1d443a787430b3e16343eb87d3101a1d64394872d0bf60d1c196832b084601dc05280850bd62af4043887e810b1d4c3a889c7010a21ea144c62d0b85045e5d6812f1755020e0ac8089022e04ac041849107320fc41de819082ef34f424e8d5a825f1d443a6910e82570374224865321b21132041c1170b3e165409783ef0322166c2c6812b1a7a05dc25a88051966036c0414177822e04ac5d4817702b2167c2ca812f07de04c402a80d501121d4c3a8874f0e9a1d0c2cd8365072e2e044dd8b89170e0dbc3198563065a43845b7872f117a14d4264917a825704ac0ac4177822e022408081591a8e04ae2f18698822f04bc0c8811702ee0ef208bc59f0b2a04bc09583ef02b2095c83e8131001601543a98751138e045c13980550ea61d442cd8365170203ec87088c284e71d443a7874d0b3616542c68ebf04e6148c25a86fb04f21aaa139c0052111095e2fd80550b3e16341b483570846091c55b411780621d4409581590b3e165409783ef02621d4c02a89c7065a158c00580d50322166c2c68365022e1e5c06d8111118603ec5c084b50d161cb4406878902fe06561ff8af4826316341ab818b030e04c483e41778b360d942cf85950112015487083f102020fbc3a8874d0b1a0d5c31685fd1aaa2f4401788cb0066040c2f68c590f2205dc4a3412f80aa1d4c3a8806116aa06545a185fd02b20654857808907321d4402a859b06ca037487088b302561d4c5aa818906d20d7c110800b07162f540818c5d01b6120c097906d16a106563a880550b360d9404480dd21c222cc09586b90ea62d540c4836906be0564110858d06ae05ec1c88b4d01f6269c09881868257015406a80890ea20da41b2835f02020874095819503fa0a244ed412b80aa095c04480dd0ea21d342cd858d02560e5c1ca8ec302f6115c25a864d0d5602f43a7874d025e0e820bdc59f0b1a05ea095c365011204041b481fd06be015412b821d001a04ac1c88273017a0014857858d06d20d5c0c38305012a090c3b88e58860b167c1b480b308560c140354273a15e0da41ab907d212a091c1398ab7153104ae00680890b3e16341cc812b02f741f40948422825702241cc874f0e9a00140bd81d1039e4684035812b074309e437d417b8f7a02f4060817a851335445f081df19d1095e3a987510b3e16541b4835f07de089439340558112167c2cd859506d20d9402a8101002242f4006801300b204441f780b504ae28443a988a31096294c45a89d284af0154006819107ca130202cc10104ad015602a8007018202f402c412d802e3652065c19101ba1d4c3a88095044e072c2ed89831ce1020e69e8c5d051246ac6ab40598196016402a8083074202240c8874f0e9a166c2ca858d0252148c37d8279085a12d42f9817b073204b40e983f1010e2bd403643a181aa001c72b8b7d027e32fc06080d51a86064404483f509220e821fac80503210e86878839882f702242c6859b096a0e641f8819104e605ec64d40b1925a268c08c8afe8107016402a80070196020c5be8e57027e0fda041c055000e422405e836906be08842cf859507de02240c887510e9e1d342cd858d0a461bec1c782790caa1aac25a85f3073213e41f8860880ab0164065805501ba020c05880df00720dac1fa865321b21aec1d043f580aa06441fa83a10997433485743a186d20d7c110859f0b1a0d5c211824709962f9461882130741132e2cf859507de064435e879c87eb0da41af82210b3e16541f781910b1a0d5c1f28be5019a30344f18423048e1e742778ad481bf0da41af82210b3e16541f7874f0e9a132c37d84e501be1aec3a9874f09da2c8c3a9874f07ea17b44d28119125d13b651d88f70232256206fc19101be0efa265c129007e09cc1b4835f0442167c2ca83ef000a064406e859b0b1a0d5c32a85ab0dea0e3c34484ed048615f43b884b5099632ec06f8bf10d1e01d41098a711469132e224836906be08842cf859507de1afc35d84ca8d7f0da41af82210b3e16541f781910ea61d3c22686bf0be217bc1dc8b648d7f1d4c3a7887d134a046c49744ed86d20d7c110859f0b2a0fbc1c78089032213b435f84f90f02373235fc36906be08842cf859507de0e3c1b4835f0442167c2ca83ef01ba1aec2658a11149a29c40e946bb83220f9435d44cb899623da276c59f0b2a0fbc0c88cb301be13b41de468986d20d7c110859f0b2a0fbc1c7808903221d443a683991f4a) (ReplayFast.packedGroup 6 0x32e73480db05b60b5c04484490e3e06c465d80bd0e0a1c8c39080dd0ea61d443a7836906be17fc31786310196176c0ea80e304f60a940e48d0515e6072c10e867d1455038e0308e690e0a014c5d580dd0e9e1d0c1b4835f050a09c4334866508ce131c23687ad214e0ae411085c1146d036e0308e690e0a1d4c3a7836906ae038c13a8b1d0bfe036c1218a8e81c70224734871f00a611240d88cbb007a1c1407180e70ea21d3c1b48357020217fc06d8243150a2a0c32f8abc82031d4c3a8874f17322b4c32f8b7281cf03743a987510bb201842d48e6900a60dbc1ed84e51625038e734871f00c203743a9874f0196125c58e82090cfa170413a916681bf2e4c6b0408980c2195c04440cb8c5a333a044c0cb00c2194404440cb805e39a403080cb0e0a192c69f40cb8cae0182055c7051aad022666c8d3c810f048c4e140858236248a033ca8f15221b5c54540619cd2014c06e87510e9e019c2d585e500c21c146ab8681229e0a14043808880c3018403380dd0b561d3c1b4835f015608740438a431cae0214029874f14861fdc3a78a5700a61794065800d0e9e167c1b48c0901c623f405a804510a1032e8bf805281570184033805301ba16ac2f28e690e9e0da41af80ab0196088401b800b000e395c06080bd163234f427d8cb28197014c2f280cb07be277c2fc40cb81962b5c10240cb80a603742ca835f006e002c0e080730532456c0b140ab80c239a427286de80c3019c02980dd0b56179473487530ea2166c2ca836906be0b5c4b680bd05020184055821d044206ac8a782990bb6351c073851b091e429a055c2d700a603742d585e512da02f401e8e69160602ac043837315ad02ae01780bd0502014c06e85ab0bca39a43a7859b0b2a2a0428d8d3d0156453c14c8d57091e31742378a6281570a1402980dd0b561794044c1a919b5018658180530bca1d341b4835f0e0a1b646ab803100c2453c044408587be17e2033c0dd0b5639a40428b0301561b5c01885ed00a601841e283cd00ce0da41af80df229e032a06fce6906d20d7c1178af30197087454a820080cf01842fd836906be0d5c1218a2313ca08840338e57000d02ae7348085160617ec029836906ae02ac065824301be0f1486082090401032e0558e69010a2c0c27285fb00a61d4c3a7859b0b1a0da41ab80cb0ee2036c1dd8b1d1706091c72b84b9096a00ec208839508c60dbc1eb40cb815639a40428b0309ca17ec3a8874d09221aa406d84910e9e1d4c58e8e5708ca1d343a886a901960e645a240db9cd200bc38f862d199e2bcc33e820081971d343a884910d5239a402987530e9e0da41ab83bb163a091c72b841108ca2d12055ce69005e1c7c0428b0309ca17ec02987530e9e166c2c6822d0bfe08c48598b1d1cae02ac3b88c390822346c25c8b8308ca2c22055c0530c3a10444aa40858bf639a402980dd0ea61d3c1b483570b5602ac0658771048602148a780db01be0f3c55985ff171d037e859851e81b739a43828ae8810b17ec1b4835701961dc412180dd0b560d7c10e80851446083c6378023198d032e73480dd0b5602ac38f836906be032c10e867d010a2a5406d86d90401036e3a785cf14b9032e73480ab0e3e17ec02987530e9e0da41ab914f1ac21c140658b8f217e0f4c1e790b30a3e090c579849701ab001c00585c0819717ec029874f06d20d5c31685ff0bfa333c579824315520f3c55940ab8bf6014c3a6836906be0d5c018802f00c217b41e283c916c229d450b821d156a453c1218af3045d022610e85ed079229d2043c0530bca41c2042c053078a0f3c1c740598b8e3e8c2fb405589ca427a029c0d500a6324402a808500b2018402981910ea642f4006812b002628445f683e506fd02162cf85951d81016602a800d00aa42f402a8059010a084c3a98a5300c2021c03081910ea60dfc06684cb1ab5021e029819113c60b04643408580aa016403081910ea602141bf80cd1812278c60640858026284202cc089032203743a9874f06d20d941af835707ca300408090bd0026016408a8c0508b602ac04285f10bde2852042c9d106ee275202ac05500a606440038129190e021c0428179032a3052043c0530252321c044819106d20d5c1f28bed006604040bd8c15048e320c1ff862d0ff502160298055000e04a464381910b3e16341b48357010a00cc60a8423048e0ffc1188a9a810b01842c6835700aa001c04281870ea61d442ca836906be08840b280df0e4d021602981910b3e16542c6836906be0d5c01a803907de2fb4110818b06d630541f28126810711bc228405580a6064406080bd04e604bc0668c8c80a703540c887530ea21d3c3a1859b0b2a16341b4836506be015404183cb07c20f8c042815901962e1c5cc85ef14fa088410e800b026227340c78053000e09cc3cb80db096a04443458087060a13240828b7718aa455c247405380aa032c3a8874f026227340ac8085170e0da41af80830ea62e642f78a7d0442037475f90d906ae00cc0298257048e21fc618807b157904c60ac874f0ea20154065836906be020c3a98b990bde0e8453e40cb811205643a88055010a1d4c04185eb17020da41af85f114ee088410e80dd1d7e43641ef859b06ca0d5c870808703262f5435c813104ae0e444e38033156e03e412180cb15e1064e0c9875100aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6342d08367097e31fc40787f30e621a2c3c88b15225216e43cb8b170ba22be421884cd0f591e5e2cb835d0daa1c6458c819b1162133c38286c48f23063463f87e5033622c40ce885b0b3a0d8c21985f70f5a16e426786d1162d12fe0cb89950ac60cb40cd88b1033a216c3a2859d06c6063415f82b705860aec4f88ad9162e2b143c48b1508661e44368874f0d161a845868731161e12fc8bd47918b72175c31b8af90fc613343eb47898b420d9c2e991288f0f165c1ae86d50e32065c0cc80e5010e1dfc48e8b19060e26542b1832d033a216c3a285a106ce17ec31f8b150bfe09642198067033622c40ce885b032e26540c6836706aa090c123807703022b640e589f100560afc3c0c0a70eb21ea20c0c0f9056e48240c04087832e066436e86d9010d1dfe0cb81990dae0216042899a8efb0034036477b99460f945f7477187d6003449983db0b06014c1c3476f858a0aca3b5c39b242d1d8e1b3835d0332067442341918a8606423adc0bd05d20a02263c4c70cb61b023a9c73d0ff21d023a8c571030d1d3e16786750da51d3613280b48e870e5c21b83988e530f6c21a83dc8e4f14fc1f745778aee1cf2391c29b0c961a1a390c0bf0fb6146c2d484648d2f003434b470187d60f5a1b2c5e7243d08be19781c106ca27f2071c4350ca6038c3298fa5045e118a35fc5e507b91af61d585af0bb91aee038869104391a66121808c8d2306740cc800b00d91a3e14d89fc8d13065c0cd8aeb137203e445d467d832e066c57789bd01f222fa336c19d032e023a332c19d032e198e208808e8cbf1b1c34046438e0a17e231ad1a70f4d18ce18387108c532efc00b8c688c3b2ed400b8c128c130b2c16281d084470ba4018421f843e0d6c11141b986c20d641628221037117de12c84330c6d12ee16184cf021a465405344b78976162425b45f380f60ca40c045cf858e09740e581fa8b8f0b0c36045c3803e199a2e0c4fb08a1168e2d481d303a209fc141833104ba0b2c14b80308b3f136426883968b371abc35584a90da509de2d38277038108662c385930845085e10b82190061165619d856f0d4e1d022c6c1590731160e01d841107b111361c8844d0d7215143dd457d8732189431385e3026115a63218cd3225115462f2841707b1147e0e88337058a00ba277c5b7037d13b638b871b0b0e15043a087008997150438c42c983d60b240e844c189be1aa2258c5690de61cf224bc4df09b61eea24ac33f06ed11b637d87010c8e1c6a22dc57306761cf222bc6210c5211561309128889b02242b687bb09a20142216c0130b6e45c41ed86b909b2159c29e843700a110ae1ca83990157159405543f78e0a19a21facd390e210f4e27b845082cf15340b343cd8a92059a1e5c4d109710f162218640877708fc0e943a18a8a0142188c1bd062206fa1c7c43508450dfe2b9873e86ef15cc5ce43738bae07f21b6c5191f490dae13581ce8157134c055436987d20ea40284365858e0af21afc3390ae2062a1abc33303150b6e2ba85770c510af6131830b00610ae60f585de851732640a48c4684eb003c0cc819b01724392139c01101d909c60ce8197033622dc40b807d1125095e32b8460845f134410dc56d00a1080637982828393188c3148ac3039d06c628c83da834b19541404135866615ac09a8186832b0a6c13e41938caa09fa0c8c31702c5063e01d85e707b50626350920282f71354368417989a2115425a41778afe16042c186d9064215420b4c2d30f5d057e15e865d0d8104c62b7813082b3024c04885710672329a098c33b0d4e1cf2097c64b052e09f2095c6110c7d04a6894863f024f1c6408ac5e302232cd438d4105801203aa080c5b10375039e33683150b56178c38c40e38a7e151423140df80e601b413280b281bb03cc07682cd21c100be017901281b700bc0af40d5805e489a065c02f182102ae01787b4811300bc3484061805e086a029c02f2259014601785a280630db4017c053005e179c06e90a8805f01441af836900a601842d487530e9a00c43118e33005e2bcc10e90ad082e0dac044828b142200f41f5800d00dd014603085a90ea61d3401891930c4500be03085a900a600c4718864b215a105c71680610b52014c0188e310ca2192c734808916060b5c3a9874d0c46089c85687510e9e1c1401780ab00a218d45cc8e5b040617bc1e182090311014603085a900a600c471886571cd21c142c6859b0ca212c432590ad082e1d443a7802100a230e46158499170d02ae0308053006216a485684171c6205a2044c0610b521d4c3a6875b006301843258e69011200bc055803101ba1d4c3a880cb0bda08bc2ed81d5040608b46818af3034a338a065c089005e1c14734408980c219440448e6900c216a402980cb1ab6035432580df0e0a426427284fb196600f405e83db07be17e41078ad71672001a06ac0cb00c203543258d5681ab035406580891cd2014c3a8874f06be0d5c3828b211cae0bcc01e8663000e11bc0088c5c81ab39a40658d5b01122c0c36c9099011211243a8874f15fa2e1c0bb8c86819739a4030871f0196192c6b040cb9cd21c7c044844900a61d4c3a78705036232ec01e80bd01b60b5c06580e301ce29e406a867c81cf03743a9875106d20d7c104821d22ea125a071c0bd00a600f473487050b36165408090a3223d) (ReplayFast.packedGroup 6 0x191c0cb88e5063e0d2c2d08367127e0b0c2678253225224f417c86e5046a0bdc48586790b5508d60cc819d1062096426782c30e9219640c68c7f0f460d343f9916f0f261da436285c70b7624a411a8199032e23942ce85a10ac2157449a893b07220ed211ac58f06aa1a2c3a085fb033206744188259032e239411a890504060ddc109893500fa280a11ac5f300f6008c11a42f98332067441883670b42021c4a0834b127e0b0c2678253225224f412c87490b2e0d7438d8659032e239418f8067031a03942b182d918fe203c3f9872f0c5a1b12129c199127e1d242cb835d0e321c6c32c819711ca0c7c0ce8831031a16841b385b90ff216b4362863f0fe624f412c8c7f05f20bdc47c890b085e176a058c58f06aa1b943b08752810f065c0cc88e5063e0674418834b0b421c0c17e8087127e0b0c26784c70df602c42dc84a104a6093c12c88f9120a24f430a86fc89431c0c37d84cf05861d1c0cc819d1062065c472858f031a0d5463f87a30fe61ee43f287930d861a2c3a085fb0e12434c49e86130c2a24d4482856100fa1004013823481631c0c16184cf098e1bec3a38199033a20c42c7818d0b420d9c1aa9129127a09642198c7f069a1fcc3b4877501621b0c869868b0bf61d02058c19906ce1684894893d0b7624a4400819d106210cc26782c30e8e065c4728067031a17ac05884a10e22161432d865d02e605bc5019091021512860cc85350941131e3a38199033a20c40cb88e500ce163c0c685a106ce0d54263873d01ca158c27585b9225224f412c862d091113ae0cb819911ca158c3a3819d10620634275893d04b210cc63f87ad0fe61c3436244eb832e066447285630e8e0674418818d0b420d9c31f85fb0e5e2024406880f221631fc362824f0e1a24143eb8617085224d2263c747033206744188067032e06342d0868b098e16e436187e70fe6200c63f8253049e096447c8905127a1bf430a85fb0e560392263c68b00ce1d1c0cc819d1062065c0c685a106ce44a46a7893d04b216ec2f58c7f125202c43f984c709430dbc49b42dd8ca20aae06082830d4e1db2043c2fd0e8e1c0c0cb819911ca0c7c0ce88310696019c2ce8363031a16841b380870df6039415591290da21b4c6a7893d0d16196431682590e56201c407916918fe1c4415d8535121619d449b42ab80ce06640ce883117be00b401589290bae23ca050c02b17bd021e381859d0b1e0d8c1aa80870e821cf436785e30c8e1bfa043c2fd0e8e065c0cc88e5063e0674418834b00ce06342d083670d161a7c48780f9056e323c399863f127a09643d187990555019e2c783550daa019c39e80870d3e1a7405082e5032e066c2cb835d0daa1c640ce818d033216841b3899510b62c6448e88b1161e2b643a3853b060e03fc261855d056e0c943828c890d8e44a458a825908661eb2050c6d50b1e0d5439e868b0e7e165c1ae8719032e06340cd84eb09f613d416e8349010a1d1c050811b0ba6291c4c984c30fa21f0425040a18e8e065c0ce818d03322364413890d123603e415b8325098612843e190c70e161ddc3d187ab0142043216ec19703321c1a043c0670b2e0d7436a8719032e066404382dd0e0f047c08e86db11d50b7636a858f06aa1cf4345873f033a06643bf82dd0e0e174c08d8827086610a448f8613122d1c1e1a484cf0586165c1ae86d50e3202143a384f509d606740c681990b420d9c05187d70b721fc489486c10e0e1eb4398811b104e096448f4731833a065c41d8259132d0b762cb835d0daa1c6404283490b1e0d5439f873d0d161cc416e477f832e06644cc811b124102160cb819901091cc60ce81990ba6046c1948827120610cc30a891e8ba706740cb883b086610a44cb8613131d0d260cb81990336221c08d889085bb0d141a484f509d6063426787d70fe2174a043c6d50b1e0d54033873d0d16165c1ae8719033a065c0c685a106ce066c04391290f0e0b744ca885b163222c458b8b150e8e0c1c16184cf04b21cc43ae877718fe05c40b682e39406052408542dd833a065c0c682dd05c60d2c08c89c1138620fc3bf89be8f0f06740c68199033624744a0893f1062222449e82dd05c61dfe3a382c3099e096463f87318fe6174e38286c0810f1b542c7835500ce1cf4345873f0b2e0d7438c8197033216e404382dd05c6174c398893f02322702398c34b0d1606740c681990e920b0c26786c30fce1fbc3f98799122231fc39880a30efe04642b0855d02de20c449a893b0556093c30f86a712011dfe2fd819d032e20fc2fb824f137e18544b847318bf606740cb8709023220fc2fb8429137e184c4d647098bf606740cc88310bee10a449e86131269174e2cb835d0daa1c640cb8199097e1c244a044bf823214ec4e1434b832e06640cd889502322222051c7490586133c46686c2810f17ec0ce8197031a06640cd899510b62c6448e88b1162e1d1c29d82c3099e1b0c3f787f1122217dc58a8613160e158421487d680cf165c1ae86d50e3206740cb818d033216841b3819b01ca1d14043877f132a216c58c891d1162158c29d8787097e094c12c8255049e2a0458a89f100ce1bf489485d30baa185c58b8af9160e133c016843100fa1f4c1a587590292028a25fc199123a165c1ae86d50e322c6429d8307032e26542b1832d033622c40ce885b0e8a)) (q (ReplayFast.packedGroup 6 0x48a0a5c0870692133c161819d0332046c413843304b21d2c0858559031a0d742cb836701461eb43eb85bd0fe223c436086590e36021489f8301085e2422088c58f06aa1d040ce81990236209c21982590e9615641a48363031a0d742cb836705be0be4486891b01f20adc2618c850c5a0484363871b1912399c042407d833a066408d882708661d2c2ac8349031a17ec30d861f122e01f409181110efe0b7c17c890d123603e426184a28223133c088412383320d742cb85310a5a248c48c81198cd61c6a088c19d0332209c21982590e9616740c685a10fae1eac3f187b70c6e10042dc85bb071a0ed4489410b833a0664043811b104e0d240cb8347065a05c40b68329064a0394481890d098e0b7c48f877f086600a425d4087832e0664043899502162c54088832d065203942638a8a82230664043891d032e26542d0836702162c5431f91290226048c183853b0bf6066c4588119162e133c1618111033a216c033818d029603942b1872f101a203c3eb8c7f0852093c58386171515052e2d083670c7e067442d8197132a0634263861315162c1c127856108521eb208bc563022d049e3f486c482270d742cb81268217066c04388b102322c5c26782c30222066448e819d10b6065c4ca818d06ba165c1b382590866044c09187190e36053408582ff0606052c0a78ac5147e465c015842f13e105360cd88b1033a216c0cb899503320cb40b8816d06520c9407284bb15162b64058802b0b9e27c2085c169086609643d6834d029a05443b48775140605ac085416984b205a2089c259099e0b0c183811302d305d40b9816f069a1da43ba82e282270c1c29d843304b2133c16187ad0b0a05c40b6875d1406052408941198222021c0cd88b1033224740ce885b032e2654033859d06c606341ae85970696046415f82b7057627c456c8ac50f120b7c58a80e50866158c11a871b0d9e05a4091868b15f214ec2668304846b066c4588199123a065c4ca818d0cb219d43398b0d024614dc26483f48223021c0cb899500ce06641ae85a10b2e0d9c3a587450e8e2ebc58a80e502461b9408891288233021c25f834b0232066c4588199123a067442d8197132a019c2ce8363031a0d742cb8367069a448c3d387690eea094c8b4878b15f20d144f8802b0fb22c3411a871b0da6048c2dc85d103ca2c540cf84330bda02a451f804104490d1604384bf069604640ce885b00ce1e241a28433162912fe0cb899503320cb419280e505be2b621a5c199010e24740cb899506ba165c17f8307158a15740914345833622c40cc891d033a216c0cb89950b3a06341a691230eea45a41298af902d208d458685370992031c3d6816f0215094e3ba8769099a0dda11ac6590ce2048c29d87108233067442d825504b227c43c48b14810f019c0ce8197031a06641a5808702320bec41f82350af216042bf84c90986133426789b5136e267c4e0825305f203941a284bf18fe095412c8953094226fa25fc59d032e0afc15d895312f619d40b443458b3a0d8c0cb880f10021cb434586cf0cb219c427a42f98b3a163c1b183550d3a0a3636887530d9d094e0cb819906360c844c082df01c908d60cb80870232067441f82fb0696019c1b1818d03320d7411a89530056095415f828d01ca0d144df874b0866094c18d898105be27042de82f9232e02a406180c50eca25ec885878b0d8a092432c819f05450be615f82550056065c0cc835d06ce010402181490452043c1128773033e1e341244253857e0954015834d04a61da417c4345833a065c41f818d0b420d9c31f8613098e26b404989710852252c18e8ba10f010a361a582bf033a065c08c883f04aa00ac17d818d0b420d9c3a2832104a631fc1a68149101e1da4054857b08661cbc4df85fb0c7d08d60cb80870232067441f834b00ce06340cc835d0b2e0a3411a8345056e0b0c15d8981138225ec3c489bf08660b7c07285350d161a844db855b0e5a20343eb84bf0abb19cc38d4535832e066408c82df01ca067441f843305f616741b1818d0f0a1b4490184bf13861bec2dc86591ace1c443fe87ff12221f5c39285f685bf16742c7836306aa1a7c3688753240508d616f8234898f16841b386150c7d08d60438119051a06740cb883f00ce06340cc835d0b42165c1b38235049e09644b889bf025618fc25085fb0c2e18544cf89ad01ca11b4218855f0e321cbc25f917a846b021c08c828d033a065c41f82fb0696019c2ce818d18fe1e9c1a68801234e1da41bb899f046a25ec26389c102d2196433984bf09eb1c444e144c7810e04640cb823512f60d2c0ce883f031a0a3417d87a7234e0d343b48377133e12844df8c7f10020d742cb84c70e3619ec27589b4846b06340438119051a0bec3d391a70696031411a810e89d7031c014810e898f021c17d811900ce065c0cc835d06ce12fc4e187110cba17b44bd842f045112862d083670baa44a21bbc02d08620dce08782f9829202a2146c1970e961d244df8789138108d6043819702320d2c0ce8029107d021e1a58363033a065c0c6819906ba165c1b3819b11ca20c418f808712821c6c32c82350ce619c448580ef126e0bdc15d80c909922e8c12988f30f1224f412c87a7234e43bc087828d005a067c1b9892884a700ac12a8635021d08d62cb835d0332021c4a087190e36) (ReplayFast.packedGroup 6 0x19c0c6857b085210c446f88db0222185c08580e511a623a4190824f0586122203ec08700ce06740cb818d03320d742d0859706ce0d2403e88d91076052c050877f058602942bd84330852265c4c7863f0222185c09485fb01ca25ac042832b049e0c1c24440a5810e0d24050877f099e0b0c0a58197033201f446c8533033a20ec033818d0b420d9c05280e50aae1f5c2c2880d0eba1ddc069863f0bf61cbc1a383770282262c01584a1129d034e043834901421dfc267818d032e066403e88d90a66052c05280e50aae05a2052c087069202843bf84cf0586052c0cb819900fa2364299819d107606342d0836701a61614052863f029d02960a58087069202843bf84cf032e066403e88d90a66063406985850eee1d743eb87f10586067441d85a106ce05444c7816d2252131c2dc811312d61b14042824f00fe196c1bb80a51322045c4c5416d832e01f40a58087069202843bf84cf03322364299818d01a605a62c282c3033a053c41d41518296021c1a480a10efe133c0cb819900fa2364299818d01a61614161819d107604440a7c731005205063bb875d06e5034e04380a10efe065c0cc807d11b214cc1a480670b1e0d742cb836706aa154c27984f10aaa264c4c78111132e034c0a08619029e053438c873d1a9e02142f686a30b7a08a42d5894f035e08720a6c7330299053e0cb8391081e262c2dd8d24829b16742c784b88283133c0cb819911b2163c1ae859706aa1d0439f868b0d46049c2f386ff0b561c6c33c86590cee25e42e38991018a4592093c58f0b42107c2568d2081a701f40cb80870aaa263c08887310aa6264c1a480a10efe133c161819d1076066446c858f06ba16842cb83550b72034c3a0873f0d161a8c36187f104a6262c1c881410bce046e3b0871b0dfd034e2dc807d0e62065c4cb8087069202843bf84cf0586066446c8533033a20ec03385fb022617dc04287e3060e1da43aa81270cb2196c32e85eb0bda26444bc898d01a608a2088c5a106ce184c31f40a18296065c03e80870332044408d80a10aa6155c4c982f901c9052e0cb807d00ce06641ae85a10b2e0d9c3a587450e8e2ebc4cb80e5133644a4058871a8237065c03e819911b2021c1a4859d06c6132426184cd1322264c4c582f901ca042c398811702361b44369874f0d4219c44bc897f010a0c0406282bb064e1f7a08dc10b0e62065c4cb8111033a20ec1b383550b72175c4a7802b057e02a43b287690f161f8c0f18637038617ec2ff824312d5045e0cb819d1076066446c804506de2632085c5a106ce042a088c197033a20ec2d08367086610c44cb898b0217174489440a1810e065c0cc807d11b214cc0ce883b069206342d083670fae1f3c2c287ff0f1e43543ae87770142265c89487890ba2253c4c58255057e0dda050c087032e066403e88d90a66067441d834900ce16741b1835d0b2e18ac12c80a10cb21c6c36980850b7217ac2f6898d0452042c4c880d312f20aec1bb836f1315034e0cb819911b20c1c0ce883b06c60d74088804101a602a4061802b054606ac4a7411186ba0d9c11285b103560dbc2ee410b832e067441d819911b20d741b380c70cc21f544bc8041044a067c0d5894f00560afc0f240a1832e067441d819911b20d742cb863313361c6c3388673132225e415d84ea80fb021c1a4819d032e06340cc835d0b2e066c08d8559104e01f407287450142247c219810b0e321c6c23686590bce04443bf86710ce6246448480ef0a5a132406487cf189e441427c84728223165c1ae810b0e3201f423685e70b4a1c6c32c819d0332021c08d88270142247c219819701ca1d142ac83490586133c0a5814d0b76244c0888199010e046c050891f0ab2065c03e80e50e8a067441384330692133c033818d0fae20344f68116829b063469286c509d223320a5c6b1033a0664413891f086606342dc85d90d8a1fc43eb81118a5e14b448a836f1231042e088819d0332021c08d88270142247c2198259032e01f40728745021615641a48067031a021437d85311aba18b46a7814b0efe0b0c26787ad0fae1c3c3f886c4829706740cc882717be00b401589130bae23c2088c19d0332021c08d88270142247c2198259032e01f40728745021615641a480670b3a0d8c0c6835d0b2e17ec397880b101a244431b85b902461c6404285310fae133c3bf81110da5048e1ae85970bc611b2088c659100e45a4406818d033214c438887d7060213244848675123102860cb819900fa03943a2810b033a021c08d88270ab20d2403385a106ce18fc89485fb0b72044c39780850df62024406880f0a62442c088877f0f1202844784111833a0664413818d0586133c36287d70e1e10a463f8917049e185c481407d821606740cc80870236209c2ac80670b3a0d8c0cb818d0b420d9c03e891f0c7e44a426386130c1a044c48189170126048c042824f00f610a461d87470e661fe461b86cf18661dfc35a86b707e501f60cc808702360d24033859d0b1e0d8c1aa807d0222052c3bf82df121a03e464787330519052e0ce81990236209c48184330e9615641a4818d099e052c3d5916f01ee17ca0a5c19906ba165c2988923029a1c62088c08702360664085858f06aa044203ec10b010e046c2c7819906aa01f4088c7410e7e1a2c088877f029614c4491814d8dca))) (q (q (ReplayFast.packedGroup 6 0x163c0ce835d0b42165c1b3812308da18fc2f38997135e108c0458973011a07fc019822112c1022e651819d0332022c1de83df0efa1dea051c0470052065c0cc813f06ba16842cb836706aa0fc405280a7024611b431f8cb10bce26fc4e58603194625cc1dc824701462692053c3f1033a065c2d08367014e18fc89484c70126305c054884300fe25d2054c35d0b2e0452053c3f1033a065c42089c90dca029c4b9807d812601f2053c59706ba065c4e4871b0336225c38e8199044e181c65880a1814219ac4be80ef018a310a052c3f10052065c0cc813f0b1e16842cb836706aa1c0c37d80670c7e32c43a089bf0c9a1bfc2f38ca307720ffc4d28c1701470fbc042c0330cd9019e381802c808f00a40cb8199027e06742d0836711b2239440f804711ce18fc894811311d61b6c65e86fb098e184c0424047832e066447288d9027e00a42c785a10b2e0d540238cb100ce23ac36d85eb0bda32f446e88d10df61d0432686ff0bce328c1f7805b077a0fc41ff866d182d021e113808c80cf065c0cc813f0052011c658862d195a0d742cb87190e3602c4476846d0bfe17f42f3822b1945011e0cc8197005204fc023806711d50216469809311be01f603f8c1680cf165c1ae87190bc61c6c0cc81970336220c050866b11aa238407780c91885011e0cb819911ca236409f80290e061b6c65e802d8bc600ae32a86fe805316741b1819d032e06340cc835d0b2e066c033808700fa047c08e8883103e00b4473874b04b210cc042802b0bf600a4072812306421c6439788eb100e202c401853105fa45a448887ab0e2218dc26786590b721b4c4744029805617ec0428199010e01f408f819d032e047440f802d11ce10cc3a5818d06ba165c05280290bee1f8c3eb85310a5a23ac47087190e361b943354029810e01f408f811d014a00ac0428199033a065c40f802d11ce10cc12c874b0336220c033859d06c606341ae859706ce16e4014868b0e661c64475853105fa17b43e787d10fae08a48b4910b0e22196436988e9058616f40af834d119e235418d81ab11ae0ac40fa40298b7202940cc819d032e207c219874b0336220c2ce858f06c60d742cb83550e7a1b442f188e9058616ec46d8029008e028c298852d11d6046447040a3814a06640ce8197103e10cc12c874b031a1f4c3ac801d014d00a60cc819d032e207c0cd80291105011e0cc81970336220c0c6810d234e1f44297852d11ba0dbc470402b810a0664043807d023e06740cb811d103e00b4473843304b21d2c0cd888300ce0d742cb80470e3623ac29882fd0056039419085eb11ba028c26484cd11c20dbc46d40a3832e066c0cc88830b3a06343d587ad10060adc161872d11ae23a4345920280570664043807d023e065c08e80a311aa165c1ae871b11d614c4042819d103e00b4473843304b21d2c0cd88830b1e06342d0836706aa1d0439f80a50c9a1bfc3e985e70eb217ac2f688dd04520fbc10e8041035602a401588ce814701f40cb8087023e04740cc859706ba1c6c47582fd0a6202140ce881f005a239c21982590e96066c441858f031a0d5415d80a30e821a2c05287d10f5a442c18d815f11ae0b7c47440a58332065c0cd88830986133c47182f911d1028e043807d023e065c0cd8199023a220c15d859706ba1c6c47582fd0a6202140ce881f005a239c21982590e96019c0c680e50df60c846ae8d63069a1eb42f585fd0cc21f2c261844f077a13fa023c0850332021c03e811f033a065c08e881f005a239c21982590e96066c4418067031a196402388eb0a620bf438887ff0fae132426184cf11c2238c474867505f2235407282bb02ed011e0428199010e01f408f819d032e047440f802d11ce10cc12c874b0336220c0c6835d0b2e1c6432380470ce619ec33c88e911c216ac16184cf0a5a1b943eb80e506420b641a640478b2e0d7438c80850332021c03e811f033a065c08e881f005a239c12c874b0336220c033818d0b420d9c1aa88d505ee0aec05180e508da0c842f3834d18fe1da4407872f0bfe234c1238077140601041f7822111ba011c11440a38332065c46a859706ba1c64323819d103e10cc0cd88830b1e06341aa87410dca1a2c2d5866b0cde238407788e90a5a0324051862d18b50216043807d023e06640cb811d0b1e0d742cb83550aa6155c27984f10aaa238c07288df010a1d0439f86a70d46049c2f385ab0dfe1c6c33c827c810b0664043807d023a047c0cb835d0b2e021417e82f711d6235438d80a18cf2039a042c07d010e047c08e81970332155c072855511be187c469831d0bf6066c441855311c60be447482c3033a207c01688e708660964033818d21a616ec46d8391029a04c468e81d3004e341a016c08700fa047408f8197033216841b3863f005a155c2aa80e50c26237a016c08700fa047c08e80a1010a065c0cc85a106ce18fc894811311d60bf429887470b72067440f819b1106019c0c687d70b0a1f443ff878f0eee1ec438880a511b600b41d240a58cb202840cb81990b420d9c31f9129022623ac2dc819d103e066c441836306ba042c25088e9119e0b0c32e802b04aa092446a810f033e030c15140a1832e066c0cc8883099a133c46d810b11d1021603e8197010e047c08e81990b420d9c31f9129022623ac17e87470bf6067440f819b1106) (ReplayFast.packedGroup 6 0x163c1aa85e707ba044443a80a119621d0431680a3195902862f38045033a00a40cb8199027e0d8c1ae859706ce0d54399840f1972327c0a68c9710e21c6c24c86ff0ca632a2043c079032e066409f8029077e328a03ec0450052065c0cc813f033a0d742d0859706ce048c23688790c7e32c42f3807d10e901e603c820480fb0b04651407980561b5403d8041008a00a40cc819d03360c7c03c8087102101e601585590daa012403d835d06ce08740208045005201f403c853305f6055c28187c50ef101e618f85590daa028403c85310bf101f61ae8367009208740228029032e066409f8363033a165c1aa808b014201f4298852d09ce20d44168ca909021c6a050c19d03320d742cb82fd05ee20d4411829b0e3501f6045802b063e156436a80290f3e00ac18f80450052065c0cc813f174a163c0ce818d0b420d9c1aa844900fa45bc050863f196220cc05482c10c5e18c40c088370f5620943a084c30d4e20ba050c197033204fc014809d8bf6026e091873303ba32e203ec0450052065c0cc813f005616742c7819d02fe05f405480fb196201f4417408b80560c7c36a807b008200a4043c53305f6055c3bc879b05cd012603d8041008a00a40cb8199027e00ac2ce858f033a066c03888131092213c41083df063e1564024853305f6055c36a877922de1f140bf817d0a06140405480fb089232c4426807d82461ccc25a407b808a00a40cb8199027e06741ae85a10b2e0d9c5f78221042601ec1f7877b109501ee0cb8199027e00a4022836706ba08845f78213033a212442780490daa208417d85330056156418f83b700f3140c3e687a105cd01260ce835d0b2e1c6465e86db10a101160148197033204fc015807d00f6328c022803b00f101161ef819d03320d742cb836706aa0f6c1eb85e70bca1c6465e837f0d7606740cc835d06ce2fbc11080450426012447c86d711f901ee1ef819d03320edc3bd8071001a0824036803300f6305a03ec197033204fc014802b033a01f4104820f0426324c5f7800b011601aa03ec029032e066409f802b0b42165c03e808719460fbc07480c5182d01e603c8c16810f065c0cc813f0052026c60b8203007606740cb8086813700ac03dc07b040501f60148197033204fc0158ba5031a0d741b3819b01422fbc11088f71146294451d85330ab20c7c17d807d1946029436a818f0a06305c3e687c7013602743c18c7f0f9e04240aa40a586ba165c38c8cbd0db6295a03ec3bd00fa080a050c19d03320d741b38071043a1a44045c033006e305c0748ca280cf06741ae85970daa1b6c38c8862808f16b436385d8805b13dc1df402b81160284015859706ba1c6c3728fba8057011c01582fb0142022c0338197033204fc014858f06aa00b465887410c9a1bfc2f38ca3014a029c2f580a9182e02c4062c033219a19b2058c19706ba16842cb836707de08844ac40a987fe0ef2053c58f033a065c1ae85a106ce270c42189650a66088402080d700ee0ffc21189b0814b0bec0ce819706ce0d542f681ff0426270c42189750a66035c03b8246805b00b4045402b811602942f1802b011602942f1835d0b2e3eec38d40a5808e065c4ca8533033a20ec050808b00ce066409f80290b1e16842cb835519621d043168cad0146179c3728ca313360c1c2f5898d077a0fbc1ff804101ad028e326835d0b2e046a050c08b00ce00a40cb8199027e0d742cb812308da1bec65885e7014226742ff80a512d502860cb8199027e00a4033808b024632c43168cad06ba165c23685e7008e06741b3835505f6028c29980a1108a029c123807701ae0104021822112cd029e0cb835d06ce25dc11681ff1932259c666821c8143328c0508cb0814b32c4651836706aa091c052866d00661dec16040a586ce0d541218cb10c5a32b42cb835d0e3616a42d2862b0b1e168420f83ab0d7a17640e5867304f9028e6588ca3032e2714050c5ff0bfa08aa045c029032e066409f858f06aa32f404580a10e7e028c36d86d91389028e50789948143065c0cc813f005232f40458705196a019c2f6858f06ba0d9c1aa80a3014a26544ab896b0dae02844ce40a58b1e065c1ae836706aa1b6c36c895f12e22714050c73d0c360282051c197033204fc0148cbd01161c1465a80670bda163c0ce835d06ce0d5405286db0db220fc4af89c500fa1cf405189ac814b065c0cc813f005232f40458705196a019c2f6858f033a0d741b38355132a20ec4ab86d700fa26744c7873d01471864050c6450b5616d410e408b832e066409f8029197a165c1ae871900ce011c5d289c3133614cc36e82fb139e022c1708197033a210c12c818d069a1d540ab8043008a17e2045c19b032e226415b82c3130e0b7c4e6407d844e06740cb83f100f9019e0148197033204fc0ce835d0b42165c1b380670e3232f4045863f0142270c4cd88430dba273c2638613014e01f44ba40a186ce16840cb859706ba019c38c8029033204fc65e808b225218fc2c783550e0a32d405189950dae02844ce40a38b1e065c1aa86db0db22714050c73d0c1a1d82045c997137e1b6c4e440678116028c0238029032e066409f835d0b2e066c05285e300ce029c44b89c901421c6a053c1970b420d9c8948613022626c2052c08b014600a40cb8199027e0ff4658408b814600a40cb8199027e)) (q (ReplayFast.packedGroup 6 0x95e2ba8186809f095c2d28005004a0afc05c80bd05860b642db8ef91e6e11bc0a4821308a213941ed83df009d0afe0128257017204de2d982bf05be08348a3820d004e2fcc09b820285bf08a471b42bf857e08340138bf3040644347b342d98b6e16cc7ab42c38b6e38fa15fc5b31c950aee10990768573089c89041c9847e072215bc5b71d9904de0ea8227026d095e2db82568557009479f428d841e027a0bbc02102ed09de05c8ef884cb09a411a4259804e3d9a12bc38d0042018a12ac20f00e5094e2d28456849f006c0138249804a36ba11ac1cf03a60b1c0fe422382ee02ce75480171b1501e600d8d8280c7018c11185b3018208bc05c80bd00f238e4124824f046a005c79d80b31ee5093e6fe8da101663712124cf211bea3dac81b8103050e11bc0674235802e3bf2116cdf5002e3daa111c0c10456018c03c85b301720094111822d017a006c6dd80b31b5508b6012801b1b6501e60608079045a08be7b680171bed08b603c80c10457006c0128db484530a1c8fd4225804a3e3203cc5b300f1086e00b8da083b3005c6ff41639eee005c700414f85621ab209bc1cf1df501e60b180b9029e16bc2d283eb00f2139410d8417080a0fc40018137208a4124228846703b20e6c1c241378b4a01e427280030b4e04dc77e8f231e4a18b4228845308ce124424e8605070a3c9c1da871d098107668909201044e07540ec81df039e37ba0a7c0b9029e0094111c01b1b35053e0a78025003636ea0a7c5a5029d086e2d2893282c703040b18feb01824622108c2b103a5058e2d9816282e70cf40c34163817216940b18ff1029e3c3a0b1c0b90b4a00947ab8ef9029f0fac09bc07909ca020a031c0c102e616cc03180bd017204dc7728e9d1d7602cc770413780c604da0a5c4ed244104de05e80b9004a3a8c7558eb31d3202ce237813680e70ac48d24069829e052a031c0c1017202f400180050b4a01a449983eb010e01bc039806306b602ca034c5a5018202e405e89330006021c1f5800500d20c5c06f40698b4a01a455d8265043901a60b180690421018e0b180630423150c03c41ff806244ac2ce84b283f3159c45c41f79d56005c6c641f585e60a0a0f2c2cf0da505de00d817680d706640ce806a83c708e40e641b9825a3aca0d8c32f00610656197817e831b169c252859f08c106267528185802e361a0c0c3dd0e52086a0bfc33103a505f639986f682f315ac0c24177804a360a075c19b033203aa0bac4a5075e0e5a0b8c0c102e105ce77180251d5905c6158827e82df008c74c416d818209fa0b4c2d70135057e252839682af14f42a283da8297052c76b4155881e0e62078c00901e1054621583dc81c7146407280e307b9053e013814d804a3a9a0a5c0231d510506207812b872a0e641ec80ab07b904a687084e109ae0e4a093c0eb21ce03ca091c32f0445036e01a80da823f00dc3b8411b8b6a08ba08cc5b70899045e1d38368822b10b41ec4087886a021a089c2c7037104462d99132821f16d4391410d8cae03d2085c1f906c207da084c0210b85041e001827681ef00ec33140ef806e1c02074c56502f1039e12d812a81cb179c0d840d78b620ae2069c64b0329032619c8750818f136c3a740c580761992058c3410aed029e26a8188814b030412b40a3866a12c2050c657210102762db86b88137195c802408b8632151c38c40878b26166421b8387070a16cc247407d8a56161c294407b8c961a1203cc03707b5019e35981df0b91016e10681a880931b8c4d94045882e1afa015c71f0d3500a60cb8199027e06741ae859700520114024820f192601f42d0819900f606740248209032e04fc014820f1926002c0358037194600cc2c7805b013a0664024807b033a00a41088041008a00ac0cd886710b220ac40a8559063e14cc033405b832e066409f802900f60124104819d041e324c005806b0066305c01b8ca307fe026c658404980f60104022802b032e066409f8029174a06740c6835d06ce066c024821d00b60f7c348803719460f841f180871062206442d807905f60c7c050815710ce1de486a856122de1f3c0be8107177d021e02d83df06ba0d9c024821d0052065c0cc813f00f61a4401b8ca322c216dc022858f06c606742cb83550772022c36a84f70e3232a404384810e7e1cf465a86510e0a16ac30c886a811700a40cb8199027e01ec1ae83670092087402d83df0d2200dc65183b907c60104022802b033a066c65e80a110562054045885881430d741b38049043a00a40cb8199027e016c03d83df0d2200dc65180330b1e168404ec09d0845022e18f855905f6019e0ab877922de03dc0be405b808a00a40cb8199027e067402d885710c2019c414808b1979016e1ae8367009208740228029032e066409f819d0b2e016c03ec719197a01e403e8087810e1b6c36b885e810f217436e888080fb01e40148197033204fc65e859706ba1c642c783550e7e1cf432880450052065c0cc813f0b3a06742cb819b00fa32d43828835103609d41558c43091e031c436407d86c60d741b383550b6a16ac2f28ca309ee32a4240867f05f2117203cc029032e066409f8cbd0b2e0d7438c8045033a216c43b86d90e0a21e465a864b0b6a0a6c0ca82df0d01016e024807b00b60d741b3821d00f201f40438045033a065c0cc813f0052) (q (ReplayFast.packedGroup 6 0x8742ce80350b1e12e408686d70b6e195c0608007027206aa245c48b18f106ae1b38355039e199412341398cae08740d5809b027216aa36bc35d06ce002c11046c5802a2eea35ac8ad11521a3445746658cca16aa09cc1390dea036a332c58f06ba165c1b385e3044219943574035806a1ad435ccceb004a31c235ac0350d33009c0118c7488e303f407f888e806b06740cb835d06ce0d54110803500661b1434c4035806a036c35a847115be1b5c61744718b6e087206dc58f06ba165c1aa86b8806b0d741b380bd0db6088410e859d0b1e06740cb81990b42002c01a906f00da036c2388c268db702f410e859d0b1e06740cb819906ba16841b3801f19de0884005803500da11c406d46d9891e0e2a36bc01f19f51b160ce8197083a023a35dc58f0b2e148435746b586ba0d9c35a86a50d751ae6179852700511ad635a836706aa17ec121819d032e023435c46c38de21bbc01446c18b1e165c29386ae8d7f2eec00a8c128d771ad435c417d8c9a05f20efc1df03b6330a35ccc130046307a35bc0171795187630e8015003a2eea35ac015003e2f02357c0290b3a163c0cb835d0b420d5417980bd01b508761ae836704391a9e2c7819d032e1684046808f047e107a245cc850152304a243c48709160142351c65104fd1a7e13181fa866b0cd4179469b8c963192348c3ab03f51a2e0f481d08d0b16bc2ef45ed8ada12d224bc4970da101ee24685b300f50cf633981d3067a00c2199c65701820ccc2f64679802613bc15e81c08cef043430a84d10ada12e233ac2b10ce5151e38b871b0a0e151c30a467383a209740e944dd8e821efc2b7810c89af135c26e846083cb1944355860509aa0792338c269016919be268854700a119ae2f184c48ccb00d401b85268cc70cdc1988351069e0a8c32582828cc30bac0d245338cc23f0429990308cc3198482084fd1f85198627c84f71f95197e2db81bc8237192c14d811a8c77098c31d463788fa175a0d8c2c5036118d611b91be8c6711bc84846318c960a02317ce0d0c57005c7c1461f8c3e3ec47d484f71f4d187e88084fd09f63fd230dc2af030d13be00984ee89d713ac8138fb709fa406a275c4eb09f613dc7da44eb89d63efa30ac6572229173e0ab85ce878714fc1e185268c270a6c2da81ba8c0b194415886ae8bf302843b7809a8bef449c29244b79e8612da2f9c09b034a01f22f6c3390505095e0468257012105b632b816c8a9f153c0b245eb8ca2195439d411b82360a022ebc64908c5098619b82610061039e0f585b10376039c66645d38832474a067c103019d1746324848108c1173e268818082fb178c0be45c98a7a13442b280508b87170c1c445c78e52450c1ee45c3871602ac23145bb8ada108a1d0c389070e13441d04585875a334c2ec458387d60e1a070c5ad01c1154e00585528b03000c69940e38bce038a2b0c5ad0ac105c6327817082231924088457f84d615a22bdc2630af30c64110457788861bf21fdc5b107f5158e00b8df282a300ec0a845618c8a197a2afc0bd1e81157605c8f2a8ab702e478a455981723c922abc01b1b7d154e0df81c103d2085a21fc43f0aa515562ef855384d618fa29dc0231eed096601282588a6f00747b945358bca18fa299c4fb207514c62b787388a5f0054708452d802e3852295c0171b3114a624e8b488a3f007476a4503881a0e62280c4f9036d13fe00b8e1c89eb005c6e844f383d606f2278c0171c2d04b600e812c89db13dc8dc907489d713e480e44e9802a36fa273c0bd1e71138600e8f82899f02e478044cd89f6132617286e08643005c19044c788220e62261c0171b2d130620e91b302b20e942ea8394897f02e478244bb81723bea258c0bd1e8d12a6769801d1eb1037e2a480de8947005c00e8d88894300546d74489802e3822239c0171c1511b600b8bc680b318b402c444d81723c1a224c5e721d910ce05e8f4885f702e417d443181723c42217c00303d60eba045c68501161a02216c5e7215110ae00b8dec8853005c6e0441b802e372a200cff900ea40421fec01d05ed0fee66681eb037e147c0de43f587ea3ce400c8daa87eb008c1f9c0171b850f8e304802e87c3005c0118de687b7005c0118df087733c0c0118f1e875f06fc13781d0874b107411f857d07750dfe343867f059e05ea194c01d06510c6e18d8eac86ef008c7bc43739ea200747654305860a3de20a0c5e502810da60118f5a869b02e477e434b802a36c21a4c0bd1e750d1e05c80bd1ded0d1605e8f3c868302f479b4327864e3a92196c0c11f090cae00a8db2865300546da411d895a0e5a068c11d01a10c9e00a8dac846708cc890432584624482190c0b91b490c7e00b8e12863b005c6ec431b802e363a18bc0171b910c1e257841b07310c1600b8e0286070ffc1e043018cf21be217fc5a5000a054217ec44901990ae60ea82b9039d0bee05e8f0884cb005c6e74159988a107411f83bb236609940ac42f9802e37ba17bc0171b210b9e00b8dd682a303140a84185803a0612171c01d04450b86254839682a3160c2088150809f16dc02742c381823d4209bc0c105c1013e027838d026e030405e80251ea23d3c79b84f907820efc1fd83e500c60b0a09bc38d004a02e40108063026d0afe06082be809f0304027822a85c302e477f42df804a391a15fc0bd1e7d) (ReplayFast.packedGroup 6 0x36e1b183550566163c1b387410486053c35e80db01f6040c07585ff018d03ee2ce83630da20d542c78741008203ec33e8a8715da27a42ff85bd1a8903ee2ce83630da20d542c78741032e03ec4b48989130a17fc3468d5881f716741b186d10082066c07d84f30d6a22742de8d4a81b701040cb819b01b622ac344414f8b420d9c31f40c78082065c0cd80c7091503ae02080eb19f5040e0208197033619f407f80fd113503ae1538d5881b701040cb819b0d1203fc07e8896818f01040cb819b08e103162c7859d00d6021425a859706ce0d545ba8235018e00a429180c502aa091a063c06b0b1e167404284b507320d9c5ba8235092a0d8c0fe81d1072e051c32a835d0b2e09e413680c70b563eec1bc871b000e1bdc1e88522818f0b5c1b1858f0b3a01ac25a8b750da216943748681018d0216035835d06ce0d5404280eb05e6036c01485f9018a17941e78247210e08d2075c65701d60d8c1ae81030d060a8a081c08506ba0d5434c40858cae03ac035836306ba165c1b38355010a00a430a82d709020a8c0b682b3018e26cc2d5823506ea1c6c1ca84950ded031e1b1859d00d61b3c2d083670b4a178c31f909b167a08d2042c0c10cae03ac035859d06c60d7428c80850b4a1bd437385f30546120433f86d1035a0eac00686410705021632b80eb00d60d8c1ae836706aa26cc0fe8fbb0546026c0b682d7056601c659e81ce80d716741b1835d0ca201ac03880eb0182031c256810d0ba20214151809b0dea1bcc4d98270810b12b4060810d040202142db8013006a15440de40c780d601c4075836306ba053c081817d0546031c37a86a1014105f62d280c10ca2174424084630dea1b9c30680a0818f01c430a814f00d600a43788085006a1694328801321ee09b435580c704e60df20a7c06b00e203ac1b1835d02063eec15185b721d9040e038817106f90216060858f0b4214642f3836d0c2a0214256810307aa063c212410386f610b2038c62900821adc03580710bce3eec2908651136616741b186d306ba0d9c1aa81ff029e0df2038c06b0b1e165c2918071010b0d742cb89d902fa16cc38d4071808211b427c90bb005219442ce858f06c606740cb859706ce0d54038866d01260214000800504860ac40e8827f020612cc84381fd0b6e09d414d84490db1040e15886510b3a0d8c86286050de226cc7dd86d280e3010400e836706aa091c0118211183d01ae1ae835500d60d741aa86a5018219441ae835500e20ac40fa40718b1e165c2938199033a2aec075804100460d541ae82f300820d8c0cc836703362fe48758bc1051601c408188868d4b0bcc01446a185620df234cc2f3013506be00181ae8c9b315c62f86b318c51836350867e8aa30d8c1b384ad0d220e5a224c5b70b42165c22483ee8a43031430e448b92de03e4453421d833a066410e42018c9a18141588200858307545f942718da61aa20dac24503a5051e1ae835500d70bcc035413b80761542090c041004a1b5c5e1407199320b94683406b8052163c0cb81990b2e149429080bd027501063628c13036a31e402083df033a066401a807107ca2faa020c6bf008206d463c4041808232241db8035028e04847dd85e3001a01ac019848a824306740cb82710c1a04848c980928243048430682c118e2107434c46418b42165c1f742c18d4a04861db85a10b2e0fbc6428271028e0edc01a81210b420d9c31f8a5305821b0c52c4121876e00d41388c85008232240a3836306ba16841b38355166a0484320862d14a51a96306819d032e08fc86680928c1b051c1db804119124764245427184262faa0a3c3b7006a010464481970332036c8fe86af17d602f409e8001028e47f44d58028828f083463685b523f101060a38beb0cb20104306827100661afa306c36306ba002442a4271833a0664306806a828f051c020828500b609d463641478d8a304c0a381b5818a09c20a3cc79028e31a461f8041050a06d427284f918fa18542339090836b424c63c41478cb20d8c020835d0546004c3628665182503ae05d81b480831b14609804117d6003401986a50ec501060208beb01d630fc1ae83671d1231b42db8013028d1a960068199033a2aec2db80350381199605e91488c1b2aec01a40eb802202e407544f3915a03ec5764421803a2ed21bec6990d71077e1ef809c83b70ffc86b41d783ae077c67b41d783ae076c66a4289841a027a139c5b109e5087601a8070836b06640cd848304e506be1be8462835b0eac87e413b807a04ea0d5c6ab0c1a176209cc1eb0562074201ac035027208240394139835604e410e835d06ce1f820d5c58f0b3a00d425a8139043a08240ce819906ba0d9c0d68c45073206ac2db83f1000a000c217822100da0f7c1de8d29074634920d6c139006a0d741b386a50d4d06ae1ae836703c2088209cc21d0b3a163c1ae85a106ce06ac09c84b50732108c2db8adf0d76088209cc035043a0d741b383550182195c09c81cf048e0884210800b0136001c0da86648273195c06086bf006a06ac10e858f0b4206b40d781eb000e04e4332846308460e541cd8481002e2f6c5e78bd317ae1acc1444421806a08740e8826d09dd06ae0d582719776006c63a41ab843a09d40d5859d0b1e12e42d08421004a2f0c6118d1918963434081849d04e11b5e00b8c748357))))) (q (q (q (ReplayFast.packedGroup 6 0x11d600181ac8893000c0028095011e11242e3825e889300142248474821707f408582c703a5017e22083ef00be0e222e1c20f0b8517ae21c84228baf134c22280508b9f084c64045c98036388a2e3c441070d15360448fa4828715340a14513817200442418657031d11b6231851300a105c60b882b108d90cee2b284b90b22149a148c291052e00c216ec51d056a441c17891550cf63d9437d833b0bc60b7426e45c3842638aa024c6e500910f1600183c5072d16f601d80fa8b470f941d144138b161794209406580ca19c422283868b431c4c1f7459d81960e2a0d6c3ab0359077e1cd81de8b2f1b743054173811e05cc048458f800a00040cdc5b3033514961ea83d9007a1492209c41308ad15ae0138dd28aa7152c38c44cb8dd6132a2a8c0bd0051153e00980fe84eb1b9c13a4535810a0e1a291c409074e0e4a290c3e700a1142e3e482990782064a279c0010ace15ac04a40478d8e169402385df04d709ac0f944e388da05b2259c4810bad12562018c50891709fc236c0a1052b0c240ca867308d9056e14a8660820b056c08244878076038a231c46508c611c6255819188f60142037c0b9002216dc14c83c104fd01b6036819100dd11b6304803088bf0ac48aa43c7800a169c23084ab08c606341e38505074e0142224c437088a023a0d6c5af072e0e540d685af07890cfe1cb85ed072906be2d984810c920e0c0d78388863316941ec424d83aa13ba0fac41903e908e6179827a83f7030401441bb8566079c01841b386a60abc0fd402f805e041e16b8b3c805f0cfc21281070bd600bc0d982930062097403541b384fa0a040e5824c820f0cfc212823900620a4c0d9833f084a08e40188293044e169c0dd81cb04f6451408341bb884a08e40188293044e45140dd41b384fa072c277402f867e109412d8031063203ac864802f0bd606cc13e82b103961efc39d83110b4a1bfa212c2ad0d150936001824c823f0e64628811e878f00041c283c7072910860018407895a0fee232846107321d0c2b3853d0b3e014208cc30902310f8e2b3843500a10f4626f86ce878b15b40be411d875604721e0c32f038206fc16380ce86eb179c7dd4087810e3142120c34f06b60902186cb75210e0eac2b68374828b146c1f583e707d200f4241847700a205142b885750e4105160a2813d061a059a1d0c64b0b661a1c00880b90c6203cc187913b0a9d0df612e824106a207ea1bdc43d07690dd60088387071210d40a740d5872a0e5c21a80d486af142c3768051088618820ffc08d03fe02520a1c13d06ae050a1aec62506ba1882095c5a70a3611942d385a50a3600f4095846286031464231426d8b4e1694136830086df0434095861486cf166426a83970849091e1a7835b048d0d8e2d9864919810d7619f873c867b11ec1aa833d0b22161c1c8835d1982193c25c435d88f60cf41aa83910b2616442d783b486ab0e141c180030b4e118a19ec45d08be169c679433787aa0f5c2d2800107150b562078c5108f611dc02884ab02a90af62d7909b0d7a0b4c154cfaf16e90a9e2698050805300a434d428b84d617541e24279841e084c72842758b4a2d72138c2d509c64382051c2b101450196220806484c3083c1098e5e848710d488e421d838206fc13d817f82fe033a10bc57d03a5060600981cf03a213bc32f833703010846129838a840316948e1411fa14e047c07740c787d6031a0ffc43b0ce107e6257839883eb101c02841d781760044241818e838b15ac2b8810c836318b430341ad886a0ec41c3419d88c207e4232419b8c9212040c741998bce05420c7c18f08c1065e285805082370a0c13f8195061200c2014c0290235063e01485c2830300a41f1417d80520e820a7c029090d051e014866e828300a4130412b8052173a091c0290b8d04860148180823f00a42e44119805206c208bc0290cf10456014833c820700a42a940ff80520fea07ec0290255038e01480e281f700a40a040f98052047a075c029042d03a60148122815700a405540db8052168a06ac0290231033e01482bc819700a408b40c780520452017c029005d031601480d4811300a4065408580520222030c02900c1014e014805280a300a40284031805200c2022c03b00890196032874c808300e40c18474805318740148197033200e402080bd02790106272804080d716dc15440418242148430e8029007201040ce8197002e023c1f883c1178d00a60148120806b13e484940298b1e16842cb80850b6e004c06785ab006a00a403591610792148c06083ef20de1872035c06b010a004c01a80290b6e031c06785ab04ea163c2cb836708ce03a41cb839906de0f3c10e85270a462b7c33580c10ba2026c14280c518ae316c316859d06c61b443268be7189e0f945aa40c796ea03a40d64035810a16dc06785ab002601ac2ce83630b42165c1b3803521ee06f414d86cf018e02142db803521ee09b416b9190819f195432b8146818f1a440fd809d0bb214d41f7863f15be1b0201ac35d06aa0bcc2168034818b01040678bbf21222ec2042c58f0b3a01ac04284b500820d8c1b38355028e195406282b303e6036c2f18c451366090406380eb03ae1082075c041032e066c4a440c786ce0d8c0f98041018e03e407580ff01fa223207cc1c503ae2f02075c041032e066c44f80f912a1) (ReplayFast.packedGroup 6 0x15403f8e6d1ce604a473b84f7010638ec14c84ef03aa3f7c1cd87bb08ce0f4a094c07f1cda39cc094849d1c8104a65978805054a4554729405580aa01d473b40559ce604a42d3804b0e0a3b1c142828100aa0b5c73684f70dbd04a673980551cda13dc22884f7010638ec008846707160f7c016407f9ce60156060865700fe16dc00981d7031e38ec233805523d101fe03a8e7700fe119c30a80a509ca124459782a501420b5c589407f8d6627ea02ac285050e05b404d8e5d00260f02021c043081e05541ca85e500fe0f52021c15500aa010a07dc5d50afd02be141830904fd010e057804281e7143c2824043881e1794079819707b200f401b80431f1a391c79f8213013d03ce0aa840f00fe0e52021c043015f0b5418b840f072a03ec0aa83c700fe0e2a04cc0ed025203ca021c40f00860e540aa807f853a032c2b784128087103c2f283d5032e0f640aa85650a4a150429e85430b2612dc01e85bd02f200dc18b829d0bee08448b080af0b661a7410f80431c2e363c6e48d771c2605ac10981368087010c7778ebd0b86027a021c21f008605ac7e78e551f9a09e404c870510a1010e166807f107a268446e89a9134e010c32d8e8c859b25744b189651072196c04c8e8c80ff17bc2f889b11086272403f845512e9065e14e840f072a055426985e5059a12541b8845707aa1cd40cb42cd881e0e542f290d9059a0f5421e84570e6a032a166c40f072a055426985e50a2a0d5a094c2cd02510c5e00080fa853b103c843427183ce07a4018411798a63a42078c3ab236101ee08b848d00f602e414e827101e102b67ef80ad165d0c3e2d6864b01b6471c15682af00620a44140830f0d0d0c5632387150d010bfe12e905e85f70304243426d8b4a1954050826d1805055e0ab84d900a1068e10781a285f3136c05242c585020a0c2fc82c5069e0a8a170ce4d002e35fa16cc4ab08fa01420d3c285034d0b0e14880de8583195414186ff0df6178c2ca42bf8182151c18a8660822f0a7408b42b989322d22098c13108b60e6215bc5ff04fd09de01c809484670b1c165816c83e70b1c0f9419386a6190208fc2b1023719cc02585a70236182413f40f987ca0aea06fc66103260ab401840d98096000c00283eb214e160c07c80d90b3e0e9c208840d01be014207cc04b01f20f3c08f41f9803615aa096c41500a102ae23c84a708b9013e170804b000600141ca81f90196014489383d6809716dc2d7804b025a3d4c027812d009616dc1a082c305820adc02780ab07e20bfc096804b0b6e0b0c13b82d91d4a0ae411982be85830b04096804b0b6e3d52027c12d009616dc0278f4c858304b402585b7009e3d3400280fb025a012c2db8341056e0b0a15fc12d009616dc7a542b798823d3a13bc12d0b6e012c13b412d857e012c09685b7056e10c405583f105fe0b042d7855b01723c5c1928e9a856f16dc025812d05f60adc15f42c1809604b42db82bf000a03ec21882fb056f3104789412d809616dc09680bd0851057e1d4815e825b012c09680c10b6e0c720acc2e5162504b615f800502b20edc07d82ff057e012c2d985af0b6e0074011812d1da20adc15c8ec482b30afc02585b30b6e007401180171bbe012c2d785b71bb631047648fdb02b20ae47fc42bf8b6e013c0258cdc8453005c6f0412d809616dc0968ece8437008c0a4c0171ba504b617f8ff88097012c09685b3009e14dc05c812d009e08a410d834c826f1c144b24063803a3db2025c04f025a02f42db8063041e02e409b85b30292012c8a38fc8829304b4027820f1e3238f410182270582073a025c04f025a02f42db8063041e16cc00282291dca39fc80c820302924694113804b055e025c12b4137826e008c2444137825a013c011834c825b04b405e85af026e106c2af4137841e04b405e85b3026e0d1c8a38f44826f005c09680bd0046370c09b8017025a02f42d98925054a0ac46e784a31ba104de09680c1017a0c5c15f412d825a03042d982f9026e08a47c442f98b66030409682f904520c7a17cc0c1064104b62d9820f099e08a400282f901f60bfc0968f970fba3aca17cc2f9099e122611485af0b663e4466f8dba85f3133c11485b30912133c01182290b6613e40db82f9124a0ac4326c0171c49133e26780b90c9a31046d1464d8172001407d82ff1b4e182c6c044cf8b5e005c66f84ce865b337c196464184d2095a251c49d165d12862508023094512862508ea70032360a250c01f003a1282170c3a905c10bde17b8eae848f091c11a462985f23d9a312c35103f91876113906a8c1b37ac00a8eda857311bc15c450d8a1a0142305c20f0fb90ae62278491072e0e641cd83f105724802303c2130b4502ae1ca85a5000a0e641ee80ab07b110fe2ef843f0bb115562aa85d88a0b141402846058d021a1c26d89308bff0a54141453f8672061a26fc53f0ece149a0f9c25d039607ca1d0c28107821a8a0d5c5a503550d9e26f836683770b1c0dd40418b1601020f2c2b103c906ce1a881b2828b02fc0a24117891a0e82082c5b7022d02de05b81048be710f4503436389020d8a180c65306010c362d7830c848714fc12145d38bc6174a03dc29d00f5160e00685828787159c1e1442f8b6210ba0adc0b902b5132e18784ca8843193c21043e38a7e0f8a095c0bf0255171e356856f0d55)) (q (ReplayFast.packedGroup 6 0xab415791c901d200c4149828083df02642df83e318a105060e981cf054a075405640e78ae61864211406d80da12842d881eb02ea301c0e780ff0842195c0fd84250b5607bc2c285db01ce0a4c0a04279801600a2036c5b900da0edc08e425d85620d8a08dc425023501260258048806f003401b421f8902087a0c9c25d032509d6025844884d719441d041478b0e051a0f7c1ef0d99047623a811c815711e4055425388ee11c206fd0f901bd08762c48366840302f413c41f5858e0bfa08dc11b043902fe05f83ac83db158c7b441a7803a461a0a1c5eb210d01c615e8179098a0d84367406d80da183432b806d018201c41fd865701821294256815507560b3c13582330d0904c627e84c880e3195c06083fb210e12942558071028607d2038d087095a12ac1db84230872069c15e406d80e20b6403681ed02620fc45b341ed9f2a0074779413181820d1c0f6806d064204c418b84ab094a195c628847108c6014412984e50d2e0ff48498e4883db01b420241478a82051c30a406d81820c841a38131062e129432b806d04ea0b3c0f683910402185c90e42018722073c10085cd0c1e16aa100c2010c4507b61ca81ed0b9617542d58611039d07b62be8621039616942ed406d81820c841db806c834f17a407041618c3a073a038c1a707ea01c40608347055e0ab418b835f095612941908657076e0fc41c88161087207b415782ad07f107b61af82cf0bc207b4174875b06262e5c09f407181820d1c15782ad062e0d7c25584a5064201c20d3c0c1068e0a9418b84a509220c8432b81a7075a48941ff4405862e03041a38321054a12441ffd1e107fe00ac7ca80171c3d0ffe27f8f92875b11b42848462834f03041a382af055a0c5c1af84ab094a0c840d38071872a0eb402885090c2a152409f82d705d207b403841a781820d1c15782ad062e0d7c25584a50642195c1db839102c210e40d3920307f316b42ee81ed052e1d6a0b0c42300a2471c28480e90062058409f41a7887217840ea81ed034e1d6a1facecd003a3d4a193c185064d0cf66de80151d6907be367920303dd050e28480bf035a0cf4000814280db2dd484384ab04320e3c211843900da0af21b6c65506d90fa62048c5087cf071c1eec01907b3008c6d643d586120ed21e7c04b000606a627c81a908a10f1e03a8f74878b310416c42dd80ea3852160c49910090afe00c83c484f3403c28e82dd05e20afc16041979d5e3ad45978eb2823b194c4d985af023a0eac2f18197090211dc15e82790c721314843426d84da026a187c653061d0f160118db2878716bc1c1436d98060a02091c3ab236d039632985190bce0014001804b01ca0f7409183e908ba02141c4419180960f12091c65307ce151428c8191000a048a0c8c51909660db40c883658ade0d921d1c1c3094106a623383a2834b083410281a905ae0a140d242cf8d9e480c167827e874b126c83a4335866a11d4148415582aa04421a1c23720290c761ff824a860713dc0db40fba3620e9407d91b2846308c44f5830307fe165a187c50708fd0b6618e91bd07e909d68ef827502ea030418b82d9061d09d632483428157193c05586c904e90026004906e874742341c54355805a47fc1e94155875616bc2408155210e0f0c1c1432f87f2092a0cbc197018904461aa811085670cbc179835905650e4e24c907485570aac7e143858dd218120b4c28502d10dc6019879486d7046c854436383a61944017859a81ab035404e43358562194408f81d10cea432c0fe83590c120b4c19a827c858743e416142cb823e432a148c65105620ada0d5c2910c6105f6321870507be472c334404980060e5c04384af02f9011e32286c70ec2011c3428351058e0b2c2e386ab03561584024873e84d716bc342826b0bb107ee0f5829b03f6184c04d800b219233321abc58f21110cd635586f106690446143811102be0f8c1cc4355895a12ac25285b30902087c0cb8050869b375401843478cae122a1a0c4ad062d0cde00981ac866705b41e0809a864b0abc0ca80d28643193c203431f9e7a005c6e3431d9b82005c79b431989322cba153c5070c6d048e32983ef090211dc2f3812306c907b601881ed056501567378e6b00aa39d214ec565054d077e2b987388257089c55541218746077c90040ef841201aa036c5b3090204440428382806f00dc23d812b090603bc14e806d088a10ec18c838681df11dc23d810d024203bc04285a5070d04ae28d812b021a14d4077418d87620e0a096c4050259026618e8011031a120c05d84ab070a0e2c1d383910b4e118c028854301310c76008848301760e2c2d3846080ff063403f43178cae03041fd430989b2134c05242f58b0e1624247427988f611c42a6846d033a0e4a0c6c477075205ac0c6838280ff0bd424a827901e6103403f42f5825216942d48fad08ee11ec1cb83a70a06014216ac2690882281a166c333030d0a7623b80f2850f1204324845c832313440c84129850e12ac252812908060e4423880f306a90a1e62884ab094a04a423880f3066d09e624a80f307a9097e06c800d0fd5087e2d9864906fe152c2a08362842344a422a836a83af164c2cc848f032f0e9c1c1843518a105e61d585af0aa905ae001804b071105561d581ae826f05cc05a825f06a60bd2094c3e90a4101fe19e805080ab) (q (ReplayFast.packedGroup 6 0xb640f780f704aa04a427c805c81ef0024025842d017a0b6424c801b100a00946d940e1801207bc064c655048901f686b82d880bb41fc2e4400980ba002403e8475000a02f40aa82d9046a089c555817480fb01748c58225051a002402e80bd0555017600480e108ea001402e80bd05b20554095823480bb0024070805d0096000c05e82d9035218ba02ec3e90822131c09e8395009e2ef2022c23f0776011420b85e5093e04cc16d853e80130324195805d01ee0024260833d03ee0b6414881df00fa045c17281ab18a63a2c1458e8e83ef0cac02e833d05b201f407b84c12012400c7fa829103be0a2c80341ab96a63a12098c533212503de02e832b0192462c004822504720b9407b8b531cf103de62982de80bb0cac064813100ba01f407b829100f60c340d582af03ee0b6427d82e5167a073c11a835b04c60bcc172820f147d07de152830d05b2310482a8f83093a07da07bc32b02620f14098805d09820cac07b8ff882630cac19e834105b204c48d981d5052241f4146828917e63a0a144c2cd05820b9a098c29120fa0b5427d829105ca0ae417e813116a63a02098c289026239f215cc291062e0a2415c832f1d2d0c5e17282b916a63a1a16ac317059a13e416082d486830cac19e861f20fa457c7f490931cbd0cf60648011230904ee09d91848657032401c8756844b0894820428b89fa0b9438f8b67040e0fc43008227072a2e4414581ce863b14b47c5417589e23e32064d1bd01c21304015817480bb01740644317a076413c2808f7685fb40d4370903885cf00947d042d5a0fe4172166c0251f05094e01285568473314c72a41ab83a2074c33981fd04760d64304823881c346f40f740db81c206ac06d4245841e04720d5c2af055a03a40d54193868e17720afc5b3032504ee01d8417047e057c09d4193890a0e0a0c2c5930b32123a0afc09105aa073a015d15f059a00ac0c9408f8b16166425a85228057023c2fd802b03de086c0af83730436061405d4143875626cc5ba9087067e15b40a184928437117c19a415f82be023c7fa85fb0056060e066900682bf17ec01581ef011e060c16c8335017602240af907d001a012c0d482e6830717ec01581ef011e199422f800d017602240afc01708d6375c3038d7081773d3c17e8f58811f17ec0f7802b03320c9a044c3e916ea05e484384d50bd900ae015808e80ff104401d825f026d00ae015821b04a600ae0f7807f01120f1405e8291095202f40af849d030602ec01582d7054a09ec0e986630489060e28f815f9d4a0c747ad408980fe07bc1e2807f03de02f4148907d0112057c1f8824b0655057e1cc8041096d022605e907d1eb6022471f407f864e07bc03f80f702be3ffc16c861f05ca0cd43708ffc82bf0cd42638411096e15c409ec41104be09d207bc29101923ffc7fe82d90c3e1322064c291230a05442638411007616a41ca82b709a6032425a815501ee15942f983d680ff057c02ec0bd052200e433284c708220e5403f84d3096a145c0c1804100ba04f217fc0bd22fd0b867ec806d24090b360368e388217073c1ad810a84ff00746d641efa2be38e20c9c1ef0032064a129c3e71e95043630a83cb021907be1ec8dd2835f000427982cd012905d66ee80171ea9057e6eb80171e9d051610987dc825b16cc2cc83b30d961552088c7050be903c605e8290807b146c30a810d09a200f423d8145025a0f5a062c06d019902ee27b86e0813300040d6408f9bb2005c7a8408987ca00b203fc03900da0e640478183096d01c600c8dd680db0d0432b807f00e2022406085b70026063c03683e904a60fea038c06d01e201c2044c07f011204a404480c100da41f432b815f07d2118c17084e52125022604c807f01120f8419e4089818201b403f8657062e130415b815f07d21244152846301120df40d740998176026205fce491ade337c71f40998132030432b806d02be04441f4827f017e118c04481ee81770304036907d0cae0c5c26082b702be04441f4849109560a94231805109ca141c1ff82ff077e0f940ba4099818201b483e807f0cae02ec04c85bf0072031426f43a19bce005c7af4391804600646df437d8c5600ac00b8f7c835f38340158e068327005c7a54175802e35f45978d7882ab08dc0c981ce823b27bc1024071823a01c205dc0bb214501c6036817507d20eac5ba807102aa02fc22c81ae82ab0554038c06d02ea0fa4038908683bf14c40ef839886df005c714432b802e378a092c1d50e6d02061038081024904a62398f8081971094174406d80fe01b4195807f825201fc1cb8399081a032a1b3c403239d0d8e28d803d06dd07de8288b2f20a501b603681f686bf182c7be432b803a01b4195434d80463ada1a3c3d10bb50cf67a781c71ebd0c8633981d10c4a0912162d13106fa01aa159c28306be04fa0f7c2b303dd09fe0608657058907be13f80af05460d44179415989fa0562062c15f0ca602ec24181ef01890a7e0df869f03810936142824c832f06fc31d81c082a70a7c0a9406d874601b40888196834f2c14015852a832f128432b80c1056e0a9418b8491064201b40cb81a685ff2cbc7cb802b1f3d091e1ad824685d347241a64197832e128432b80c1056e0a9418b84910642007400b8d97165e36520d3c06d034e0bda0cbc197067a00545978dba83f7) (ReplayFast.packedGroup 6 0x126142846707ed007e024801f0bce070c69b81510941002e00580ea8093004c02481ad1a6d012602480b7053613bc0ea91d70412007c32a8019004636e40a58db6816f01248ec801e809316dc15f80490322007c88380190191012600c80490016064402b80b701a2368c0d48d9c81a302dc0c88285003e2b7c064831f1c12381c041846f01a24182064c023235236aa05bc0bd212a012600c804903220a1400f805715be02dc0118dab1ade18cc6dd4049803e05d402b80491a6d02de6b685cf1b4d012617880bd15be0a4c32a80130306059c33280fd08460e541cc83a90a1a0aca00fc11d003e097c69b401f803e0a6c0c880570386004c02491d709de15441318579021e119c06485c10415007e02b811d1a6e02dc009813d003e05ba05bc11d1a6e0504009813d016d05060c8811d1a6e004c09e801f00320bfc0c684fb1b0904f68c2866500ff01fc0a0813c82b313ec18f404980261a3c14d91d704c6192c01485b70092022a08ec2bf02b20e44009811c82b3009c00985b702ea015c0e181590052192c347829b23ae098c0458e6300930b4c23a86910092125a0acc17506ee004c0ba801f003205643328d8e832300640ba9000831b020c6ca41599b92385c0ac8e128313004c2db81970626059a0c1c2f50ece0e2a0b3c3cd02ce0e2a0bbce7b23d23a02077c1d501dd05d6013806d084d00de00580c10cae16dc01b818e82bf008c0138db0809f10440279184808301b420e91b1188a010465541578c8e12040cd9207071203943b3843d0e4e0fbc2d082870b2219fc25c86c707690556009819a81c7000400180e2801f003c05c850a82a7003c05c829904d503ae07581bc829718b42fa85c50e061ac489a405787ce052c02b40c78bce031a0a5c65500dd051e6da80251bed015e0e38056828715c41cc406f853202e403740b7803e0d3202bc05707b901be037828080af015c0e180b68193009c29d4057819216dc00880b905320704093819700ae001a099c0110822461412f813304ea05062b884c6826700448be807e816f16dc00880b905320704277829f04c60b1c168835106b2088413d80b705e504762db8354817f02f405f407f892a01fa086c42504b903f603681d6810f01b4043408f80da023a07bc06d021901260368048806f0fac01b404f892a013a079c06d0ced03c62c9814681d300247ee40c983e2054a039c19f00e500260048078817f0bc41b640b38c921a0a04bc5e506c502067a8806d1e9901e60398189026601ce04b808100e601b403c8ea8812f01cc03682e281030084040408986620bca040c073003a00540368db080fb00946de407382ee01cc0598073017e0c6c021807d011203cc0218eb709da3aaa03ed2250112020402181170422174c7f783f1012e01f475540bf811202fc06480f0817f01cc05f831b01d23abc66f8d8281d303a41528089098612740d340f38986127400b84531b3213dc6c640bf8caa086c05f8eb5041e01d475580e1023902fe32a821b048a038404bc0171b2e01d46c64073812e022419480bf00e602061d5833f035a0eac8ef80430b22167c76083c280e701cc2768073017e010c00e80f301020d12079c04301020b6484a80f281030b9427d808081e73dec722820d238a36ca039c0bf00e603cc00e8c4118a60b6421990951c9d03ce02184e0817f02fc04b40f1a10e0eac5ba80f30ada0e3c0af84b4817f02fc03980f10a5e03c400e8f7904623e32078c60b003a3e6c2768f7c817f02fc064c3670b5e421c1d58089067e08742aa40bf803a083c3ee8db9238a3e3a044c0f1066901ce064807280fb01d41918e4d212a01f2039c0f700e6025c32a821b028501ce07b807301fa007404482d90692069484a8e42811302247b54073843602fc00e8072817f00740a082d9017a42540d280be828331041af40f781ee032608b80c881ef179c32a89b301ed041e0a58107039d03de1ba80f70bce195407082cb06d643e412381a1029504ee2d986490275019e1cf8066827717942d54133802a09fc6c3412b8b6612048534129802a380207ec60b207903de00a860b1bf503ce036830d0b5e2dd484381d70b7503a619081d281c3012c00180050bce125407e840d0322055c2ce40bb802e390a04bc01d069502260ed8f7080f703a42c04045808a04ea02ec3c9031a03ca026c0171f110026004805d04360174260807b0112038405d8009009a0b7400b832c809b083c02e907d234a03dc6bb83e50646013473083f1012e089c2c640f78012337c03a905881c301ec004805d03320c1205dc07b001201740cc8ff50436060a03dc05d017611d4002807b017a055430e823481770024064807b80ba1304004819900f6086c05c802b080101ee02e800904360174260800903321004004805d0332195415b82ad017643e4070802b002245f416c815b00f600c411b80f709f206dc11440f79ffa3fdc0a08ffa81c301741f484c100120d0c5ba817909aa195410d82c3059d01ce0948f8a80bb0174095918b041e01cc81f800901c201d481840e181ee0382095c0e100ba462c095802504aa3e2a095c0f700120094094c0751ef1045e0258ade80bb07bc12a805d01c202f40258009085a0b6408b8017079e37d208bc3c71ed5017600480e100962b7c02e40f7809610b4004405d80120384025842d017a)))) (q (q (ReplayFast.packedGroup 6 0xc05e804b000a074c13781c1037e040c104806504ae003c04f84e88153013c15781d300b203040278009000603fc043807f055e0d4c026802f084a125c113823d0c7a081c1728f9f1f3611347ca91ab0c5a1acc0d8869315e10296025800304e200c40de825b0399021e001804b009a06a40438059009610b46d9801b1ed5021e060804f0012000c07f8059009601340c080c900fe03840ea839b03523dfc7ef8f7a80b303040278009009601fc02c8181019207541cd8087002e02947ef80a91c4e2b7c9008e208153021c294804c814b03040278009014a005c0268087093a01fc00180ff1c3646ac02640a5809a021c027805901920e6c06080090302075403f800301fe02e402580a501523cbc2668f3101c206a42ae40a99fbe480479940a5809a021c02c80030172012c08b80430a5206a47964087809e030400480b9005e021c00b8da8810f013c0608009005e01640c081d501920e6c00180ff002e387404392011c45021e060804f0012005c017807f0c9a013423781170b8238a202cc07f009a021c24e80a9004a0304027800900962b7c02680b901560294026844f08ce05ac1cd804b00060e2c1ef80c1009e002407f80b905763c8c02c85588157012c0018005018e06a481b91ab1e4102a60268087093a01fc05c802501522d248d5904c81532d2479440a59cfe46ac71e4087809e0304004802f004a076203fc0c1009e002419280a4809f013c038810e809f01c405e80a9015601c405e804f1c8212ec25080f900fe0e82027c0ab017a001402792250942107462281370ae209d2027c07108561284055804d00e202e405e8003000a02cc0278307010e0e8487881368167012c00181a90742005c1ed8199099a37ca054c0a91e7102ae02680710096000c05584e701b206a41d040ab815201c406c83a1079e0132054c071017a0fca026c04d01820e02026c0c1001200bc026831c814b030400480030d1e079c025829b0382192c017842501fe040c01880cf0af61814097408b84120292026c0c10012000c07f8151011602a40ea804c81530304004800300960eba052d193039901360268e0f1fbe384a026c0c1009a3f7c00b8f8481170304004839b01aa0304115822e805f022c158802e80ef01dc01082e3069502161a78339022901ce16485da80bf18d42db8013018243e42718dd520fa06ec089404780e61282006c0470902030402f8297014a003436a86490b660214148837f043e1c62042c24f00bb01b403884bc808f017c24082970c92003436a8047061216cc05284d50cfe154c1c1404780ba011c2408615014a159403684b880bf120430a86490b661a1c265809a80bb03040aa84810c2a029400686d500da0a4403c834301b60cec09d805c808f03040aa85b3008e1b1c078405d825a0172006c00d04a601b40b1405d8b66120402e80b2801b00340b7805f00da0214010822c810b02ac1ef800d02de0394054808481cb00340b3816e815700340b7848100da458403c8108810b05bc03691d9010a00840ee904a810b16cc240806d00f243b42a791610f7602ac1bd405f89020c0409580e4801b017c006835680bf120415a858f0c9216cc0368157000612cc23082a70a22017c04285d702e5017e2d9806d02ae000c259851105f6120415a82a70b1e0e0c02f824302e5039e010816e81a701b46f2806d07d901260098657066601240c7408b884a194415886a303a209f4001804b02fe0702044c5990d9e035a017cc070536079401781d2801f088c03c818103aa03541cd8337001e022c0dc808901a6039c7ef84c281cf01e419b82f681a73ad47ef8eae81170224212864b0536030c045817b21d20e5a044c291023e043400180bd0111030e14d81eb085e33340808279219218c2007c07901a604340078eed019a04e4773400f80f2034c08680c3001e039c1b5400f80f216942f3800f1d3e033475040e780f2109415780e701a6043432a85ab0096375413881068187034c0dc8079018604e62db842c81a701e414d8f1d192e43ec09c80d3056206d2069c5b5053643ec08186550282000c34781c1031a15ec30280d282830a6c2da86550c620e1434d41398b6a0a6c87d810303d610bc66681011baa44c2073c11705d1030e03c865908de030c32a80130b6e06040438adf0b560634041844f09ca12441cc821901ce050437d410d82720432044c29b01120702089c311022600c2078c657018212042e884b3076219fc078829c83233ebc17c86ce831b0bbc175827082df01b41114045808a01e2064c06d01aa002200cc01900360322015c02b1fc1059e03681088197045c065414d804205320acc0390121054600982a10b6e00a414d868f085e054487d8271020a0c5406982b1092d054614d91d7002600a4217864b0aa20a8404484970115022615880d303a60c2c044408b8b6e022a0a5c2bd02f218fc1b082a8828346b490891d68117022c8eb413da3d2112c7ef411d8a32194c03684650602134425c858706c9043e90c84bc81d700947b140d1842a168a064c6671dad01c60e380239a6e008c02b804300e1008e011805700e3007c015801f18c1008e69b8023003e01c400f83272362032456f8c4105b20de433240c9803e0c9c622849120ea0da205fc4f702b102de2f18733017d020623b83c28047007c01380230101) (ReplayFast.packedGroup 6 0x3dc284840b00a20c2404b8ec1010208d2019c03904ee0234205826900f619c2000c4e3055e000c0b880f9006e011403c91b3047e000401d8033005100ee32b80d48003000c01b8079047e46cc27182af01f20ab432b803b06e20c3c0ad80c103fe05940008483011500ee00185e315be00dc03c823f001a138c15681710b5e072439a80f70146026c08582a2806f138c15682af006e041404d403789c60abc001817100da0a4c0dd91b3005d00ce2c9858b0a4e03da010c3bb00f209c40f180308007000c050816d052a0082013c03b0091000e0018021849e00ca001c00d02e20ab40c88003004201e41a182af0cae01b401340338066138c02e403380ba05c4006800300ba0ab4010807906860abc32b806d0322009e2d789b300ca009c0f98033016a00dc07c8257005200ec0798567083d00de01e82010bd100ce00185af0b160ec407b843f0bb20e1c262844702b206ba014c093012a00cc3384027832602242ef4021800607ac061807300d5000e036800300e212f4001802102de05c432b8027002616dc063846706660a14006806d0052046401b805b00ae4124128903680b7009c0368003002616dc1998285001a05c432b80c708ce00a408c8037004205bc82182512065015e013806d0006004c2db8333050a00340b88657018e119c0148119006e00840b791e92096094481c4029804205bc014806d000600340a290488043009c01080568053084c001800d0cae009c03780130b6e0ccc14280c708ce01b40b8805b02fa47a4825904f0c0e1f7401480211dc1016e03690451e460fdc848904704023f12013c65700da000c01380e51fd9009e32b8003004e039408a402780da000c08d826122ee01c40368003004e405c8b9811b17e639f2013c071001a01b401386291fe2046c02d8e7e804f18b42e2806d0ebe009c08a81711fe5009e10781a30cba17d2001c0e70006009c32b80e300af05c432b8065002616dc0558665018e015c2c588b901ed015e32b85b70026031c23d811307de0272013c00302e2029426e802122be009c0d0826c804f000c3298021001a144c01382ad00ae07d42d5805f05460d6c0fe405f8402029407c81710136036c37a826901e6024a02bc003004205848af4027801a02840b680af05ae0a8c119810e804305c402f400380ce16dc010810d004e015c034800303d901a632b86d5020241fc23484e507be03d404e84910ed5019e013806707420084013915f01d60344034920c80cf008402b8027029a457c1db8101041e027c033862d0221019e01e8fb880af015c8af801f001a18a202bc0270c5219240724021801a008412c802100ae457c00f8f5c80af0084107806700ae3dba033d1470771008603385b700260034010865702e201bc19980c7050a0a4c23380ff004a42440768201010e09c403582091f2e05f47cd40ff9e5e3ccc8f48f3481db3f447eb91e91fa9008603385b70026195c19980c7050a119c0768e9300ca008477840ed82e2003408e8e9723d23a52033c00d22be046c0b8805b1d2e3a5474980671af500a60b8802881c703948af402985f6038c076802900f101a6036806500d1016e02d816916a5035607f80d481830304870411d804201940b7411b80ca01e205dc0bb1ae904660bb8e7e822f071409a80f6810f0bb4043411580da0b82089c06d07a9043e59e81cc821b009c0a6400b84e2002a084c3b50b1610dc1ae4107846e08ec018410187420bec0f64069821201a2069c24f01a503fe036833b01e503e60e28186810f0abc04340d782320f02025cdb9009636da05fc4510a7202fc1b74089888618fa039c0730b6207ac0c9857701121bf2039c5b100e60b242bb80d681e3004c01440498026001a001c003009103b6001811c81bb000c06e40e580060912070c00303f5037e0018290815f000c05740db8006037a06cc00304d50356001819c819f000c08d4029800600a2063c003031d030600184d6817b000c09340b980060782059c00320dd02ae00191848153000c6ea40a5800643e2045c00301d9021e001828280e707a4039408586a2021203fc01f0741003e0b7800e80ef09041624065800641f2003c003000d016600f828e809b01347c3404f8aea050a026c0091eda3e14025c0c9024a0602017c077044500160048f4a800702f40608003009e002407f800500ca106c0178065000603040278009009601640df81d5000a02f403f804d08ce05ac1cd8fdf04c90136026802f0a72019600180c1009e00240258059037e0754017800501fe02f47a08dab00ca01fc7a240659fbe006c1cd80d51e75016601780050182013c004800301fe013405c80bd050a0a6c02c8ef71e8245047a240598182013c004829b005e001400180ff009a02e405e849d00b23f4c8d58f0c80b3013c060800904de012c0018059011606f202cc04f0182002414d8285005e001405e804b0006075409e8264805f001402780c1001200bc05e84f50961001602780c1001200bc00180ff009601640328f93000a07040df820903aa027c0908fa115be3e62002c0c1009e0024001802f00b2019425f804d00960014142829b1f3a11bc0d480831f0213ec8488fa1018e3932032c0c1009e002421280a900ca09bc14980a480cb019411380c1009e0024001804b228a0702032c0a9010e0164060804f0012)) (q (ReplayFast.packedGroup 5 0x9c0c1861b0396023c01483f103aa153c15280170016384c70a80ad1c1d002e05f846722c20f7c1de831f1c1a382401c8da2800f000400485b7005e06040e582af001e002c01a8007003a0004004854f002300540254007800200242a7818103ce15a406483a70752004c00385b7006e010c10b803f00a6106409f8011031100360008009216a0a64157800b0019006e00c801b004901061cc8018807b02ac2504031815218d421280a5006100de0c081e903ce004c0ca80d7052a041201ac04f010a062a016d219033e00dc01e83a1008a01040288057008e019402a83e5005a00d202bc65101c9014600c85af061a048c5ba80fd05b2052c0bc86511366029c8aa85e88083011401e83a1243200640cf83c50082011401e83a12432006401b80b709da07b2020c045007a0e8490c8019033e011c0328c450922010440282d8808b00048068001006e18a490c8019041e0c34028403d806e18a42509219003204cc0328045007901468a38f1a808b005c77d8e891c8100f66cf8e891ae500d601a81ec803300042138019001212f200cc03d0176007c25e804501be109401e85b7002603c400c81eb04e6064c277826700c20abc60340198032003c02881290002015c00c800f01be03c4028801d046200b41ef809d22c213641da8443030a01bc2d481091ee1015e000801900c6003a00cc00100a2004c00c86650261014605280a904e20602022c019045900f6000822f003208b403288c7007a00548d48eba807b46a46e2400b884a040c149800a8033007c01e80191bc900f6013802e80770a4c067403989f6020a01ac65501c90096000815f004a00246f2800102be00e4012c15f004a09240af8de5004b00f401d80251bea004c6ff8db1093a20143328dc4804b00d401e803b004a382c00980f11c120c64152839d019e11bc14c8da2804b01f401e80250726011201ac00102be00d40048de5000200e60048248806b00f40af803b00a20e840248065007235cc01a8dc280a300f401d80510a9e37e2028c05100ae153c70c91b3077606cc0658db7074a387a028c07d00a2015e2a78e0480a30cbc0128045800203346df403d8002051a01dc071004e379412480278002009c00440378c960392019c0b3094100660138018804308f40104011802201440a7815d01b900360cb80bc80071994250400182ea034c001865709c6000407080030002080427182ad02e201e48d9823f0072199401980b1001a0244313844700ca19c2006c00302e2138c156800100f246cc11f86650066045c04d8039001a00dc1ad8757054500de001817109c60ab40008079236608fc3328033038a) (q (ReplayFast.packedGroup 4 0x400381490009000e038800d00060c9c0048019000e04cc021802a801b00040018007001a3f9c7f280e907420c0c7a5400d800e000c7f2800900320c9c0cc80750741000e0038013007a000a005c0130079000e078800700fe002400c8013003e18a4005809d22c23f8c1cd8467002200340018007003e03148164003803e001c31480131fc602741cd916108ce004403f85b7001e06a40018fbc8023000400f8007204a407c007d1e9049a3f7a006c007003e07b48b0846707a601fa005c04907be001c03f90cd00160f7c0008007003e01fc00983bf0942195433284ea80170004004801901320f7c00f80070c5201fc0058491001a409480f83bf077a1acc34a871d001e408430185fd040603bc2e2400f8002026400985b7003e001c1ca90d9183613ac3138665118e01da006c00700fe1244402801f002618a425091ab0cca01bc785400b8082002600381f9003e4864003c00703a600040048013000e002c212854f020e0084007802f003a0042005c00100760022003c00701be006c00080090026001c33285b70172003401382af01e2060c30d80df0a9e0e3407d8181011e00c40e5827100520a4c1f891d70412002c0268205002a0b94125831e802b393c1918f828017000400380df001202e400985b7001a03c401881810cca) (ReplayFast.packedGroup 2 0x1c4003802d001600040028007002616dc00f8003001235cc0a980d901e2367c1428629094218cc3328dc2801300040028007001201fc00985b7002e12840d4800500261994003801f1e71002e0028007002600ca000c001000a007c0038f610002001c02c80048013001c00580058046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34811 : (runProg 6 (evenMask 217) (s34811,get4 s34811 0) p34811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h85 h89 h98 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34811 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3879,Z7546,(R u65 Z20 65)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5388,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z2002,Z6074,Z2002,Z2002⟩,⟨Z2797,(R Z6855 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u3 Z317 3),Z4903,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5508,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u98 Z2170 98),(R Z6270 u75 75),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2994,Z7007,Z2994,Z2994⟩⟩,⟨⟨Z565,Z5103,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5721,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,Z6438,Z2318,Z2318⟩,⟨Z3157,(R Z7182 u75 75),Z3157,Z3157⟩⟩,⟨⟨Z749,Z5253,Z749,Z749⟩,⟨(R u98 Z1758 98),Z5857,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u48 Z2466 48),(R Z6731 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,(R Z7375 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4753,Z7614,(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5422,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2025,Z6120,Z2025,Z2025⟩,⟨(R Z2834 u115 115),(R Z6878 u68 68),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z372,Z4950,Z372,Z372⟩,⟨Z1348,Z5558,Z1348,Z1348⟩,⟨Z2212,Z6316,Z2212,Z2212⟩,⟨Z3035,Z7051,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5145,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1576 32),Z5750,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,Z6602,Z2342,Z2342⟩,⟨Z3225,Z7257,Z3225,Z3225⟩⟩,⟨⟨Z894,Z5278,Z894,Z894⟩,⟨(R Z1839 u34 34),Z5883,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2485 112),(R Z6755 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3596,(R Z7397 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z247,Z4780,Z7781,Z247⟩,⟨(R Z1195 u85 85),Z5460,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2071 112),(R Z6172 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,(R Z6919 u75 75),Z2891,Z2891⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5050,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1431 32),Z5586,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z6349,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3075,Z7078,Z3075,Z3075⟩⟩,⟨⟨Z668,Z5185,Z668,Z668⟩,⟨(R u96 Z1608 96),Z5792,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z6648,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3262,(R Z7301 u75 75),Z3262,Z3262⟩⟩,⟨⟨(R Z934 u81 81),Z5304,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z5978 u68 68),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2648,(R Z6779 u68 68),Z2648,Z2648⟩,⟨Z3719,Z7453,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z287,Z4871,Z287,Z287⟩,⟨(R u96 Z1236 96),Z5491,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2133 u97 97),Z6224,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2965,Z6952,Z2965,Z2965⟩⟩,⟨⟨Z501,Z5066,Z501,Z501⟩,⟨(R u21 Z1481 21),Z5678,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2286 112),Z6391,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7137,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z707,Z5218,Z707,Z707⟩,⟨(R u96 Z1652 96),Z5831,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6704,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3392,(R Z7325 u75 75),Z3392,Z3392⟩⟩,⟨⟨Z1009,Z5332,Z1009,Z1009⟩,⟨(R u54 Z1927 54),(R Z6028 u68 68),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2679 u115 115),(R Z6804 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3830,Z7497,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3883,Z7551,(R u65 Z66 65)⟩,⟨Z1095,Z5399,Z1095,Z1095⟩,⟨Z2010,Z6088,Z2010,Z2010⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6860 u68 68),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z341,Z4916,Z341,Z341⟩,⟨(R Z1329 u25 25),Z5534,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u98 Z2179 98),(R Z6282 u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2998,Z7016,Z2998,Z2998⟩⟩,⟨⟨Z581,Z5116,Z581,Z581⟩,⟨(R u96 Z1546 96),Z5728,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,Z6448,Z2328,Z2328⟩,⟨(R u54 Z3166 54),Z7188,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z774,Z5257,Z774,Z774⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5861,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u112 Z2473 112),(R Z6735 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,(R Z7380 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4759,Z7619,(R u3 Z146 3)⟩,⟨(R u21 Z1152 21),Z5428,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2039 48),Z6140,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2839 u115 115),(R Z6883 u68 68),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z379,Z4996,Z379,Z379⟩,⟨(R Z1381 u25 25),Z5564,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2223,Z6322,Z2223,Z2223⟩,⟨(R Z3046 u115 115),(R Z7059 u75 75),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z650,Z5152,Z650,Z650⟩,⟨(R u32 Z1580 32),Z5758,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2346,Z6614,Z2346,Z2346⟩,⟨Z3232,Z7264,Z3232,Z3232⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5283,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u98 Z1846 98),Z5938,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2515 113),(R Z6762 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,Z7404,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z267,Z4802,Z7791,Z267⟩,⟨Z1199,Z5467,Z1199,Z1199⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z6926 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,Z5054,Z475,Z475⟩,⟨(R u96 Z1446 96),Z5621,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6368,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3081,Z7087,Z3081,Z3081⟩⟩,⟨⟨Z676,Z5191,Z676,Z676⟩,⟨(R u32 Z1631 32),Z5801,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6664,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7306 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5308,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1905,(R Z6000 u68 68),Z1905,Z1905⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6786 u68 68),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3738,Z7458,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z293,Z4879,Z293,Z293⟩,⟨(R u96 Z1244 96),Z5496,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2139,(R Z6234 u75 75),Z2139,Z2139⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6962,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z505,Z5070,Z505,Z505⟩,⟨(R u89 Z1498 89),Z5692,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2304,Z6400,Z2304,Z2304⟩,⟨Z3140,Z7152,Z3140,Z3140⟩⟩,⟨⟨Z724,Z5223,Z724,Z724⟩,⟨(R u96 Z1656 96),Z5835,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z6712,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,(R Z7331 u75 75),Z3397,Z3397⟩⟩,⟨⟨Z1017,Z5357,Z1017,Z1017⟩,⟨(R u98 Z1955 98),Z6036,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6811 u68 68),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3859,Z7531,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4733,Z7562,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5411,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z2016,Z6104,Z2016,Z2016⟩,⟨Z2817,(R Z6865 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R Z349 u67 67),Z4926,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1337 89),Z5541,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2189,(R Z6292 u75 75),Z2189,Z2189⟩,⟨Z3009,Z7021,Z3009,Z3009⟩⟩,⟨⟨(R Z614 u75 75),Z5137,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1556 96),Z5741,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,Z6580,Z2333,Z2333⟩,⟨Z3181,Z7207,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5261,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z5865,Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R Z6742 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3515,(R Z7385 u75 75),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z4763,Z7769,Z161⟩,⟨(R u21 Z1164 21),Z5439,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2048 48),Z6156,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2844 54),Z6895,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z403,Z5007,Z403,Z403⟩,⟨(R u89 Z1401 89),Z5577,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2236,Z6334,Z2236,Z2236⟩,⟨Z3052,(R Z7064 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z656,Z5163,Z656,Z656⟩,⟨(R u96 Z1600 96),Z5767,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z6628,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3236,Z7282,Z3236,Z3236⟩⟩,⟨⟨Z924,Z5290,Z924,Z924⟩,⟨(R u98 Z1856 98),(R Z5954 u68 68),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2552 113),(R (R Z6770 u68 68) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3654,Z7410,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z275,Z4811,Z7807,Z275⟩,⟨(R u32 Z1210 32),Z5476,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6204,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6932,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5058,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1456 96),Z5647,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6376,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3103,Z7092,Z3103,Z3103⟩⟩,⟨⟨Z680,Z5202,Z680,Z680⟩,⟨(R u96 Z1644 96),Z5808,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7313 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5317,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1912,(R Z6008 u68 68),Z1912,Z1912⟩,⟨Z2671,(R Z6791 u68 68),Z2671,Z2671⟩,⟨Z3759,Z7475,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z297,Z4889,Z297,Z297⟩,⟨(R u89 Z1284 89),Z5500,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2158 u34 34),(R Z6242 u75 75),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2984,Z6967,Z2984,Z2984⟩⟩,⟨⟨Z509,Z5077,Z509,Z509⟩,⟨(R u89 Z1511 89),Z5702,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2308,Z6420,Z2308,Z2308⟩,⟨Z3146,Z7159,Z3146,Z3146⟩⟩,⟨⟨Z738,Z5230,Z738,Z738⟩,⟨(R u98 Z1750 98),Z5846,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2434 112),(R Z6717 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,(R Z7366 u75 75),Z3434,Z3434⟩⟩,⟨⟨Z1030,Z5368,Z1030,Z1030⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨(R u54 Z2754 54),(R Z6816 u68 68),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3863,Z7536,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4746,Z7602,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1138,Z5415,Z1138,Z1138⟩,⟨Z2020,Z6112,Z2020,Z2020⟩,⟨Z2827,(R Z6870 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z354,Z4935,Z354,Z354⟩,⟨(R u89 Z1341 89),Z5550,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2203,Z6298,Z2203,Z2203⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7037 u75 75),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z621,Z5141,Z621,Z621⟩,⟨(R u96 Z1560 96),Z5745,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,Z6594,Z2338,Z2338⟩,⟨(R Z3208 u118 118),Z7218,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5265,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5869,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R Z6747 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3572,(R Z7393 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4769,Z7774,(R u65 Z231 65)⟩,⟨Z1181,Z5453,Z1181,Z1181⟩,⟨(R u112 Z2064 112),Z6164,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2885,Z6903,Z2885,Z2885⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5034,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1420 32),Z5582,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2240 u75 75),Z6342,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3060,Z7069,Z3060,Z3060⟩⟩,⟨⟨Z664,Z5177,Z664,Z664⟩,⟨(R u96 Z1604 96),Z5785,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6638,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3258,(R Z7294 u75 75),Z3258,Z3258⟩⟩,⟨⟨(R Z930 u81 81),Z5299,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1873,(R Z5964 u68 68),Z1873,Z1873⟩,⟨Z2628,(R (R Z6775 u68 68) u75 75),Z2628,Z2628⟩,⟨Z3688,Z7417,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z282,Z4851,Z7821,Z282⟩,⟨(R u32 Z1221 32),Z5480,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2121,Z6212,Z2121,Z2121⟩,⟨Z2946,Z6942,Z2946,Z2946⟩⟩,⟨⟨Z496,Z5062,Z496,Z496⟩,⟨(R u21 Z1474 21),Z5658,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2279 112),Z6386,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3109,Z7100,Z3109,Z3109⟩⟩,⟨⟨Z697,Z5213,Z697,Z697⟩,⟨(R u96 Z1648 96),Z5813,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6694,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,(R Z7318 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z993,Z5323,Z993,Z993⟩,⟨(R Z1920 u97 97),(R Z6020 u68 68),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2675 u115 115),(R Z6799 u68 68),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3763,Z7492,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4897,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u89 Z1292 89),Z5504,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2165,(R Z6262 u75 75),Z2165,Z2165⟩,⟨Z2990,Z7002,Z2990,Z2990⟩⟩,⟨⟨Z518,Z5097,Z518,Z518⟩,⟨(R u32 Z1521 32),Z5712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨Z3153,(R Z7174 u75 75),Z3153,Z3153⟩⟩,⟨⟨Z742,Z5236,Z742,Z742⟩,⟨(R u98 Z1754 98),Z5852,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u48 Z2457 48),(R Z6725 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3451,(R Z7370 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R Z1039 u68 68),Z5374,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1989,Z6050,Z1989,Z1989⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z6850 u68 68),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,⟨Z3875,Z7542,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7548,(R u65 Z21 65)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5389,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2004,Z6076,Z2004,Z2004⟩,⟨Z2807,(R Z6856 u68 68),Z2807,Z2807⟩⟩,⟨⟨Z320,Z4904,Z320,Z320⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5514,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u98 Z2171 98),(R Z6272 u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2995,Z7008,Z2995,Z2995⟩⟩,⟨⟨Z567,Z5104,Z567,Z567⟩,⟨(R u32 Z1533 32),Z5723,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,Z6440,Z2319,Z2319⟩,⟨Z3158,(R Z7184 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z765,Z5254,Z765,Z765⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5858,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u48 Z2467 48),(R (R Z6732 u68 68) u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3458,(R Z7376 u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4755,Z7615,(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5423,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2027,Z6134,Z2027,Z2027⟩,⟨(R Z2835 u115 115),(R Z6879 u68 68),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z375,Z4957,Z375,Z375⟩,⟨Z1359,Z5561,Z1359,Z1359⟩,⟨Z2214,Z6318,Z2214,Z2214⟩,⟨Z3037,(R Z7053 u75 75),Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5146,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1577 32),Z5751,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,Z6604,Z2343,Z2343⟩,⟨Z3226,Z7259,Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5280,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R Z1840 u34 34),Z5887,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2487 112),(R Z6756 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,Z7398,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z261,Z4782,Z7783,Z261⟩,⟨(R Z1196 u85 85),Z5462,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2073 112),Z6174,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2892 u118 118),(R Z6923 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z459,Z5051,Z459,Z459⟩,⟨(R u32 Z1432 32),Z5597,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6350,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3077,Z7079,Z3077,Z3077⟩⟩,⟨⟨Z669,Z5186,Z669,Z669⟩,⟨(R u32 Z1627 32),Z5793,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6652,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,(R Z7303 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z936,Z5305,Z936,Z936⟩,⟨Z1899,(R Z5994 u68 68),Z1899,Z1899⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6780 u68 68),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3724,Z7454,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z288,Z4874,Z288,Z288⟩,⟨(R u96 Z1238 96),Z5492,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2134 u97 97),Z6226,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6953,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z502,Z5067,Z502,Z502⟩,⟨Z1482,Z5679,Z1482,Z1482⟩,⟨(R u112 Z2287 112),Z6392,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3132,Z7138,Z3132,Z3132⟩⟩,⟨⟨Z720,Z5219,Z720,Z720⟩,⟨(R u96 Z1653 96),Z5832,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6706,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,(R Z7326 u75 75),Z3393,Z3393⟩⟩,⟨⟨Z1014,Z5336,Z1014,Z1014⟩,⟨(R u54 Z1932 54),Z6029,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2718 113),(R Z6805 u68 68),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3831,Z7498,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3884,Z7553,(R u65 Z67 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5404,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2013,Z6092,Z2013,Z2013⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6861 u68 68),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z342,Z4920,Z342,Z342⟩,⟨(R Z1330 u25 25),Z5537,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u98 Z2180 98),(R Z6284 u75 75),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2999,Z7018,Z2999,Z2999⟩⟩,⟨⟨Z588,Z5122,Z588,Z588⟩,⟨(R u96 Z1547 96),Z5731,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2329,Z6572,Z2329,Z2329⟩,⟨(R u54 Z3167 54),Z7189,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z775 u75 75),Z5258,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5862,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u112 Z2474 112),(R Z6739 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,(R Z7381 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z158,Z4760,Z7620,Z158⟩,⟨(R u21 Z1160 21),Z5429,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2041 48),Z6144,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,Z6887,Z2840,Z2840⟩⟩,⟨⟨Z382,Z4998,Z382,Z382⟩,⟨(R Z1383 u25 25),Z5565,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2226,Z6324,Z2226,Z2226⟩,⟨(R Z3047 u115 115),(R Z7060 u75 75),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z651,Z5156,Z651,Z651⟩,⟨(R u32 Z1581 32),Z5759,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2347,Z6616,Z2347,Z2347⟩,⟨Z3233,Z7266,Z3233,Z3233⟩⟩,⟨⟨Z920,Z5284,Z920,Z920⟩,⟨(R u98 Z1847 98),Z5946,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z6764 u68 68) u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3618,Z7405,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4804,Z7792,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1200 u85 85),Z5472,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2084,Z6198,Z2084,Z2084⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6929 u75 75),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z478,Z5055,Z478,Z478⟩,⟨(R u96 Z1450 96),Z5624,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6372,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3092,Z7088,Z3092,Z3092⟩⟩,⟨⟨Z677,Z5192,Z677,Z677⟩,⟨(R u32 Z1636 32),Z5803,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6666,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7307 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z5309,Z967,Z967⟩,⟨Z1906,(R Z6002 u68 68),Z1906,Z1906⟩,⟨Z2666,(R Z6787 u68 68),Z2666,Z2666⟩,⟨Z3739,Z7460,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z294,Z4881,Z294,Z294⟩,⟨(R u96 Z1245 96),Z5497,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2140,(R Z6236 u75 75),Z2140,Z2140⟩,⟨Z2978,Z6963,Z2978,Z2978⟩⟩,⟨⟨Z506,Z5071,Z506,Z506⟩,⟨(R u89 Z1499 89),Z5694,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2305,Z6414,Z2305,Z2305⟩,⟨Z3141,Z7155,Z3141,Z3141⟩⟩,⟨⟨Z735,Z5224,Z735,Z735⟩,⟨(R u96 Z1657 96),Z5836,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R Z6713 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,(R Z7362 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z1019,Z5359,Z1019,Z1019⟩,⟨(R u98 Z1957 98),(R Z6038 u75 75),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u54 Z2748 54),(R Z6812 u68 68),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3860,Z7532,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4736,Z7598,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5412,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2017,(R Z6106 u75 75),Z2017,Z2017⟩,⟨Z2821,(R Z6866 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R Z351 u67 67),Z4931,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1338 89),Z5543,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2192,Z6294,Z2192,Z2192⟩,⟨Z3018,Z7023,Z3018,Z3018⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5138,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1557 96),Z5742,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,Z6586,Z2334,Z2334⟩,⟨Z3190,Z7208,Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5262,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5866,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R Z6744 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3536,(R Z7386 u75 75),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4764,Z7770,(R u65 Z221 65)⟩,⟨Z1167,Z5442,Z1167,Z1167⟩,⟨(R u48 Z2050 48),Z6158,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2852 54),Z6897,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R Z404 u68 68),Z5026,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R Z1411 u75 75),Z5579,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2237 u75 75),Z6336,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3054,(R Z7065 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z657,Z5164,Z657,Z657⟩,⟨(R u96 Z1601 96),Z5775,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),Z6630,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3248,Z7287,Z3248,Z3248⟩⟩,⟨⟨Z926,Z5291,Z926,Z926⟩,⟨(R u98 Z1858 98),(R Z5956 u68 68),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z6771 u68 68) u75 75),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3656,Z7414,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z276,Z4812,Z7816,Z276⟩,⟨(R u32 Z1215 32),Z5477,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6205,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2936 113),Z6933,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z491,Z5059,Z491,Z491⟩,⟨(R u96 Z1457 96),Z5648,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z6377,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3104,Z7093,Z3104,Z3104⟩⟩,⟨⟨Z692,Z5203,Z692,Z692⟩,⟨(R u96 Z1645 96),Z5809,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6689,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7314 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5318,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1917,(R Z6014 u68 68),Z1917,Z1917⟩,⟨Z2672,(R Z6793 u68 68),Z2672,Z2672⟩,⟨Z3760,Z7476,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z298,Z4893,Z298,Z298⟩,⟨(R u89 Z1286 89),Z5501,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2159,(R Z6244 u75 75),Z2159,Z2159⟩,⟨Z2985,Z6968,Z2985,Z2985⟩⟩,⟨⟨Z510,Z5083,Z510,Z510⟩,⟨(R Z1516 u85 85),Z5704,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2310,Z6421,Z2310,Z2310⟩,⟨Z3147,Z7162,Z3147,Z3147⟩⟩,⟨⟨Z739,Z5231,Z739,Z739⟩,⟨(R u98 Z1751 98),Z5848,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2435 112),(R Z6718 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,(R Z7367 u75 75),Z3436,Z3436⟩⟩,⟨⟨(R Z1036 u68 68),Z5371,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1978,Z6045,Z1978,Z1978⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z6817 u68 68),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,⟨Z3864,Z7537,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4749,Z7605,(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1142 u85 85),Z5416,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2021,Z6114,Z2021,Z2021⟩,⟨Z2828,(R Z6871 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z356,Z4936,Z356,Z356⟩,⟨(R u89 Z1342 89),Z5551,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2204,Z6300,Z2204,Z2204⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7039,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z622,Z5142,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5746,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,Z6596,Z2339,Z2339⟩,⟨(R Z3210 u118 118),Z7220,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5266,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R Z6748 u68 68) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,(R Z7394 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4773,Z7775,(R u65 Z233 65)⟩,⟨Z1191,Z5455,Z1191,Z1191⟩,⟨(R u112 Z2065 112),Z6166,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2887 u118 118),Z6904,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z5043,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1425 32),Z5583,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2241 u75 75),Z6344,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3061,Z7073,Z3061,Z3061⟩⟩,⟨⟨Z665,Z5178,Z665,Z665⟩,⟨(R u96 Z1605 96),Z5786,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),Z6639,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3259,(R Z7298 u75 75),Z3259,Z3259⟩⟩,⟨⟨(R Z931 u81 81),Z5300,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z5966 u68 68) u75 75),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2645,(R (R Z6776 u68 68) u75 75),Z2645,Z2645⟩,⟨Z3708,Z7419,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z283,Z4854,Z7827,Z283⟩,⟨(R u96 Z1229 96),Z5484,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2122,Z6218,Z2122,Z2122⟩,⟨Z2958,Z6943,Z2958,Z2958⟩⟩,⟨⟨Z497,Z5063,Z497,Z497⟩,⟨(R u21 Z1475 21),Z5668,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2280 112),Z6388,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z7101,Z3115,Z3115⟩⟩,⟨⟨Z702,Z5214,Z702,Z702⟩,⟨(R u96 Z1649 96),Z5814,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6696,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,(R Z7319 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z999,Z5324,Z999,Z999⟩,⟨(R Z1922 u97 97),(R Z6022 u68 68),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2676 u115 115),(R Z6800 u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3764,Z7493,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z308,Z4898,Z308,Z308⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5505,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u98 Z2167 98),(R Z6264 u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2991,Z7003,Z2991,Z2991⟩⟩,⟨⟨Z519,Z5098,Z519,Z519⟩,⟨(R u32 Z1522 32),Z5715,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,Z6434,Z2314,Z2314⟩,⟨Z3154,(R Z7175 u75 75),Z3154,Z3154⟩⟩,⟨⟨Z743,Z5242,Z743,Z743⟩,⟨(R u98 Z1755 98),Z5853,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u48 Z2458 48),(R Z6727 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,(R Z7371 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R Z1040 u68 68),Z5376,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1990,Z6052,Z1990,Z1990⟩,⟨Z2787,(R Z6852 u68 68),Z2787,Z2787⟩,⟨Z3876,Z7543,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3881,Z7549,(R u65 Z28 65)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5393,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2007,Z6080,Z2007,Z2007⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z6857 u68 68),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z335,Z4906,Z335,Z335⟩,⟨Z1307,Z5519,Z1307,Z1307⟩,⟨(R u98 Z2176 98),(R Z6278 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2996,Z7009,Z2996,Z2996⟩⟩,⟨⟨Z569,Z5110,Z569,Z569⟩,⟨(R u32 Z1534 32),Z5724,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,Z6444,Z2326,Z2326⟩,⟨(R u54 Z3163 54),(R Z7186 u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z772 u75 75),Z5255,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5859,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u48 Z2471 48),(R Z6733 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3460,(R Z7377 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4756,Z7616,(R u3 (R u1 Z103 1) 3)⟩,⟨(R Z1147 u118 118),Z5426,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2028,Z6136,Z2028,Z2028⟩,⟨(R Z2836 u115 115),(R Z6881 u68 68),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z377,Z4965,Z377,Z377⟩,⟨Z1360,Z5562,Z1360,Z1360⟩,⟨Z2217,Z6320,Z2217,Z2217⟩,⟨Z3041,(R Z7054 u75 75),Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5147,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1578 32),Z5752,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6606,Z2344,Z2344⟩,⟨Z3228,Z7261,Z3228,Z3228⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5281,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1844 u34 34),Z5895,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2507 113),(R Z6757 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,Z7402,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z262,Z4783,Z7784,Z262⟩,⟨(R Z1197 u85 85),Z5463,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2074 112),Z6176,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2921 113),(R Z6924 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z5052,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5603,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z6351,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3078,Z7082,Z3078,Z3078⟩⟩,⟨⟨Z670,Z5187,Z670,Z670⟩,⟨(R u32 Z1628 32),Z5794,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),Z6658,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7304 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z941,Z5306,Z941,Z941⟩,⟨Z1900,(R Z5996 u68 68),Z1900,Z1900⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6784 u68 68),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3733,Z7455,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z289,Z4875,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5493,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2135 u97 97),Z6228,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6955,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z503,Z5068,Z503,Z503⟩,⟨(R u21 Z1486 21),Z5682,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2295,Z6396,Z2295,Z2295⟩,⟨Z3133,Z7142,Z3133,Z3133⟩⟩,⟨⟨Z721,Z5220,Z721,Z721⟩,⟨(R u96 Z1654 96),Z5833,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6708,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,(R Z7328 u75 75),Z3394,Z3394⟩⟩,⟨⟨Z1015,Z5337,Z1015,Z1015⟩,⟨(R u54 Z1934 54),Z6032,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2719 113),(R Z6809 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3832,Z7499,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3885,Z7554,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 Z1101 21),Z5405,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2014,Z6096,Z2014,Z2014⟩,⟨Z2815,(R Z6862 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R Z347 u67 67),Z4921,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1333,Z5538,Z1333,Z1333⟩,⟨(R u98 Z2182 98),(R Z6288 u75 75),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3005,Z7019,Z3005,Z3005⟩⟩,⟨⟨Z590,Z5127,Z590,Z590⟩,⟨(R u96 Z1548 96),Z5733,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2331,Z6574,Z2331,Z2331⟩,⟨(R u54 Z3175 54),Z7196,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z777,Z5259,Z777,Z777⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R Z6740 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3512,(R Z7382 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z159,Z4761,Z7621,Z159⟩,⟨(R u21 Z1161 21),Z5430,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2045 48),Z6148,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u54 Z2841 54),Z6888,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z383,Z4999,Z383,Z383⟩,⟨(R u89 Z1388 89),Z5569,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2229,Z6326,Z2229,Z2229⟩,⟨(R Z3049 u115 115),(R Z7061 u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z652,Z5160,Z652,Z652⟩,⟨(R u32 Z1582 32),Z5764,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),Z6620,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,Z7271,Z3234,Z3234⟩⟩,⟨⟨Z921,Z5287,Z921,Z921⟩,⟨Z1850,Z5950,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R (R Z6765 u68 68) u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,Z7407,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4807,Z7795,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1201,Z5473,Z1201,Z1201⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6200,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2930 113),(R Z6930 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5056,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1451 96),Z5628,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6373,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3099,Z7089,Z3099,Z3099⟩⟩,⟨⟨Z678,Z5196,Z678,Z678⟩,⟨(R u32 Z1642 32),Z5804,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z6668,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7311 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5310,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1907,(R Z6004 u68 68),Z1907,Z1907⟩,⟨Z2667,(R Z6789 u68 68),Z2667,Z2667⟩,⟨Z3741,Z7471,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z295,Z4887,Z295,Z295⟩,⟨(R u89 Z1281 89),Z5498,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2142,(R Z6238 u75 75),Z2142,Z2142⟩,⟨Z2979,Z6964,Z2979,Z2979⟩⟩,⟨⟨Z507,Z5072,Z507,Z507⟩,⟨(R u89 Z1504 89),Z5695,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2306,Z6416,Z2306,Z2306⟩,⟨Z3143,Z7156,Z3143,Z3143⟩⟩,⟨⟨Z736,Z5227,Z736,Z736⟩,⟨(R u96 Z1658 96),Z5837,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R Z6714 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3432,(R Z7363 u75 75),Z3432,Z3432⟩⟩,⟨⟨Z1022,Z5360,Z1022,Z1022⟩,⟨(R u98 Z1968 98),(R Z6040 u75 75),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u54 Z2749 54),(R Z6814 u68 68),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3861,Z7533,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4743,Z7599,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u54 Z1114 54),Z5413,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2018,(R Z6108 u75 75),Z2018,Z2018⟩,⟨Z2822,(R Z6867 u68 68),Z2822,Z2822⟩⟩,⟨⟨(R Z352 u67 67),Z4932,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1339 89),Z5547,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2193,Z6296,Z2193,Z2193⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7031,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z617 u68 68),Z5139,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1558 96),Z5743,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,Z6588,Z2335,Z2335⟩,⟨Z3191,Z7209,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5263,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5867,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R Z6745 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3564,(R Z7387 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4766,Z7772,(R u65 Z225 65)⟩,⟨Z1173,Z5445,Z1173,Z1173⟩,⟨(R u112 Z2058 112),Z6160,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u54 Z2853 54),Z6898,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R Z405 u68 68),Z5028,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1414 32),Z5580,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2238 u75 75),Z6338,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3055,(R Z7066 u75 75),Z3055,Z3055⟩⟩,⟨⟨Z660,Z5167,Z660,Z660⟩,⟨(R u96 Z1602 96),Z5776,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z6632,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3251,Z7288,Z3251,Z3251⟩⟩,⟨⟨Z927,Z5293,Z927,Z927⟩,⟨(R Z1869 u68 68),(R Z5958 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2557 113),(R (R Z6772 u68 68) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3660,Z7415,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z277,Z4848,Z7817,Z277⟩,⟨(R u32 Z1218 32),Z5478,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,Z6208,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6939,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z492,Z5060,Z492,Z492⟩,⟨(R u96 Z1458 96),Z5649,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6378,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,Z7094,Z3105,Z3105⟩⟩,⟨⟨Z694,Z5208,Z694,Z694⟩,⟨(R u96 Z1646 96),Z5811,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6690,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R Z7316 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z989,Z5320,Z989,Z989⟩,⟨(R Z1918 u97 97),(R Z6016 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2673,(R Z6797 u68 68),Z2673,Z2673⟩,⟨Z3761,Z7483,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z299,Z4894,Z299,Z299⟩,⟨(R u89 Z1287 89),Z5502,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2162 u34 34),(R Z6258 u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2988,Z6969,Z2988,Z2988⟩⟩,⟨⟨Z511,Z5091,Z511,Z511⟩,⟨Z1519,Z5706,Z1519,Z1519⟩,⟨Z2311,Z6424,Z2311,Z2311⟩,⟨Z3151,Z7167,Z3151,Z3151⟩⟩,⟨⟨Z740,Z5233,Z740,Z740⟩,⟨(R u98 Z1752 98),Z5849,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2436 112),(R Z6722 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,(R Z7368 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z1037,Z5372,Z1037,Z1037⟩,⟨Z1980,Z6046,Z1980,Z1980⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z6848 u68 68),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,⟨Z3873,Z7539,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4750,Z7611,(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5417,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2022,Z6116,Z2022,Z2022⟩,⟨Z2829,(R Z6872 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z357,Z4940,Z357,Z357⟩,⟨(R u89 Z1343 89),Z5555,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2205,Z6313,Z2205,Z2205⟩,⟨Z3031,Z7044,Z3031,Z3031⟩⟩,⟨⟨Z628,Z5143,Z628,Z628⟩,⟨(R u32 Z1574 32),Z5748,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,Z6598,Z2340,Z2340⟩,⟨Z3211,Z7221,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5267,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1824,Z5871,Z1824,Z1824⟩,⟨(R u112 Z2483 112),(R Z6749 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3591,(R Z7395 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4775,Z7778,(R u65 Z238 65)⟩,⟨Z1192,Z5458,Z1192,Z1192⟩,⟨(R u112 Z2067 112),Z6168,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2888 u118 118),Z6908,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5044,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1426 32),Z5584,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z6346,Z2242,Z2242⟩,⟨Z3066,Z7075,Z3066,Z3066⟩⟩,⟨⟨Z666,Z5183,Z666,Z666⟩,⟨(R u96 Z1606 96),Z5787,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z6640,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,(R Z7299 u75 75),Z3260,Z3260⟩⟩,⟨⟨(R Z932 u81 81),Z5302,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z5968 u68 68) u75 75),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2646,(R (R Z6777 u68 68) u75 75),Z2646,Z2646⟩,⟨Z3710,Z7421,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z284,Z4857,Z7851,Z284⟩,⟨(R u96 Z1232 96),Z5486,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2130 u97 97),Z6220,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2959,Z6946,Z2959,Z2959⟩⟩,⟨⟨Z498,Z5064,Z498,Z498⟩,⟨Z1476,Z5669,Z1476,Z1476⟩,⟨(R u112 Z2281 112),Z6389,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,Z7103,Z3121,Z3121⟩⟩,⟨⟨Z704,Z5215,Z704,Z704⟩,⟨(R u96 Z1650 96),Z5815,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z6698,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R Z7323 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z1002,Z5325,Z1002,Z1002⟩,⟨(R Z1923 u97 97),(R Z6024 u68 68),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2677 u115 115),(R Z6802 u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3826,Z7494,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z309,Z4900,Z309,Z309⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5506,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2168,(R Z6266 u75 75),Z2168,Z2168⟩,⟨Z2992,Z7005,Z2992,Z2992⟩⟩,⟨⟨Z522,Z5100,Z522,Z522⟩,⟨(R u32 Z1523 32),Z5716,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,Z6436,Z2315,Z2315⟩,⟨Z3155,(R Z7179 u75 75),Z3155,Z3155⟩⟩,⟨⟨Z747,Z5243,Z747,Z747⟩,⟨(R u98 Z1756 98),Z5855,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u48 Z2460 48),(R Z6728 u68 68),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3454,(R Z7373 u75 75),Z3454,Z3454⟩⟩,⟨⟨(R Z1041 u68 68),Z5381,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1991,Z6068,Z1991,Z1991⟩,⟨Z2795,(R Z6853 u68 68),Z2795,Z2795⟩,⟨Z3877,Z7544,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3882,Z7550,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5394,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2009,Z6086,Z2009,Z2009⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6859 u68 68),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z336,Z4910,Z336,Z336⟩,⟨Z1327,Z5526,Z1327,Z1327⟩,⟨(R u98 Z2177 98),(R Z6280 u75 75),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2997,Z7014,Z2997,Z2997⟩⟩,⟨⟨Z574,Z5111,Z574,Z574⟩,⟨(R u32 Z1535 32),Z5727,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,Z6446,Z2327,Z2327⟩,⟨Z3165,(R Z7187 u75 75),Z3165,Z3165⟩⟩,⟨⟨(R Z773 u75 75),Z5256,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5860,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u112 Z2472 112),(R Z6734 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3462,(R Z7379 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4757,Z7617,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1148,Z5427,Z1148,Z1148⟩,⟨(R u48 Z2038 48),Z6138,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2838 u115 115),(R Z6882 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z378,Z4973,Z378,Z378⟩,⟨Z1380,Z5563,Z1380,Z1380⟩,⟨Z2218,Z6321,Z2218,Z2218⟩,⟨Z3044,(R Z7055 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z645,Z5148,Z645,Z645⟩,⟨(R u32 Z1579 32),Z5757,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2345,Z6608,Z2345,Z2345⟩,⟨Z3229,Z7263,Z3229,Z3229⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5282,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u98 Z1845 98),Z5922,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2508 113),(R Z6760 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,Z7403,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z263,Z4795,Z7786,Z263⟩,⟨(R Z1198 u85 85),Z5464,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2076 112),Z6182,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2924 113),(R Z6925 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z472,Z5053,Z472,Z472⟩,⟨(R u96 Z1444 96),Z5608,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z6352,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3080,Z7086,Z3080,Z3080⟩⟩,⟨⟨Z671,Z5189,Z671,Z671⟩,⟨(R u32 Z1629 32),Z5798,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6660,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7305 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u3 Z942 3),Z5307,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1901,(R Z5998 u68 68),Z1901,Z1901⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6785 u68 68),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3735,Z7457,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z292,Z4878,Z292,Z292⟩,⟨(R u96 Z1242 96),Z5495,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z6232,Z2136,Z2136⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6956,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z504,Z5069,Z504,Z504⟩,⟨(R Z1489 u25 25),Z5685,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2300,Z6398,Z2300,Z2300⟩,⟨Z3139,Z7145,Z3139,Z3139⟩⟩,⟨⟨Z723,Z5221,Z723,Z723⟩,⟨(R u96 Z1655 96),Z5834,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6710,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,(R Z7329 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z1016,Z5353,Z1016,Z1016⟩,⟨(R u98 Z1951 98),Z6034,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2724 113),(R Z6810 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3858,Z7500,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3886,Z7561,(R u65 Z69 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5410,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z2015,Z6100,Z2015,Z2015⟩,⟨Z2816,(R Z6863 u68 68),Z2816,Z2816⟩⟩,⟨⟨(R Z348 u67 67),Z4923,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1335 89),Z5540,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2185,(R Z6290 u75 75),Z2185,Z2185⟩,⟨Z3006,Z7020,Z3006,Z3006⟩⟩,⟨⟨Z591,Z5133,Z591,Z591⟩,⟨(R u96 Z1549 96),Z5738,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z6576,Z2332,Z2332⟩,⟨(R u54 Z3176 54),Z7206,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5260,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5864,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2476 112),(R Z6741 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3514,(R Z7384 u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z160,Z4762,Z7627,Z160⟩,⟨(R u21 Z1163 21),Z5434,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2047 48),Z6154,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u54 Z2843 54),Z6894,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R Z401 u68 68),Z5001,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u89 Z1397 89),Z5570,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2232,Z6328,Z2232,Z2232⟩,⟨(R Z3051 u115 115),(R Z7062 u75 75),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z653,Z5161,Z653,Z653⟩,⟨(R u96 Z1599 96),Z5765,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),Z6624,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3235,Z7279,Z3235,Z3235⟩⟩,⟨⟨Z922,Z5288,Z922,Z922⟩,⟨Z1852,Z5951,Z1852,Z1852⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z6766 u68 68) u75 75),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3620,Z7408,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4808,Z7796,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1209 32),Z5475,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6202,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2933 113),(R Z6931 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5057,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1452 96),Z5643,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6375,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,Z7091,Z3101,Z3101⟩⟩,⟨⟨Z679,Z5197,Z679,Z679⟩,⟨(R u96 Z1643 96),Z5807,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6670,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7312 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5312,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1911,(R Z6006 u68 68),Z1911,Z1911⟩,⟨Z2670,(R Z6790 u68 68),Z2670,Z2670⟩,⟨Z3758,Z7473,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z296,Z4888,Z296,Z296⟩,⟨(R u89 Z1283 89),Z5499,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2146,(R Z6240 u75 75),Z2146,Z2146⟩,⟨Z2983,Z6965,Z2983,Z2983⟩⟩,⟨⟨Z508,Z5073,Z508,Z508⟩,⟨(R u89 Z1505 89),Z5697,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2307,Z6418,Z2307,Z2307⟩,⟨Z3145,Z7157,Z3145,Z3145⟩⟩,⟨⟨Z737,Z5229,Z737,Z737⟩,⟨(R u98 Z1749 98),Z5840,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2433 112),(R (R Z6715 u68 68) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,(R Z7364 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z1024,Z5362,Z1024,Z1024⟩,⟨(R Z1974 u118 118),Z6042,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2750 54),(R Z6815 u68 68),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3862,Z7535,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4745,Z7601,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1133,Z5414,Z1133,Z1133⟩,⟨Z2019,Z6110,Z2019,Z2019⟩,⟨Z2823,(R Z6868 u68 68),Z2823,Z2823⟩⟩,⟨⟨Z353,Z4933,Z353,Z353⟩,⟨(R u89 Z1340 89),Z5548,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2201,Z6297,Z2201,Z2201⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7032,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z618,Z5140,Z618,Z618⟩,⟨(R u96 Z1559 96),Z5744,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,Z6592,Z2336,Z2336⟩,⟨(R Z3206 u118 118),Z7211,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5264,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5868,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R Z6746 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3566,(R Z7392 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4767,Z7773,(R u65 Z227 65)⟩,⟨Z1180,Z5452,Z1180,Z1180⟩,⟨(R u112 Z2061 112),Z6162,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,(R Z6901 u75 75),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z437 65),Z5030,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1419 32),Z5581,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2239 u75 75),Z6340,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3056,(R Z7067 u75 75),Z3056,Z3056⟩⟩,⟨⟨Z663,Z5173,Z663,Z663⟩,⟨(R u96 Z1603 96),Z5784,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6637,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3252,(R Z7293 u75 75),Z3252,Z3252⟩⟩,⟨⟨Z929,Z5298,Z929,Z929⟩,⟨Z1871,(R Z5960 u68 68),Z1871,Z1871⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z6773 u68 68) u75 75),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3680,Z7416,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z281,Z4850,Z7819,Z281⟩,⟨(R u32 Z1219 32),Z5479,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2113,Z6210,Z2113,Z2113⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6940,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z495,Z5061,Z495,Z495⟩,⟨Z1466,Z5652,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6380,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3108,Z7098,Z3108,Z3108⟩⟩,⟨⟨Z695,Z5211,Z695,Z695⟩,⟨(R u96 Z1647 96),Z5812,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6692,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R Z7317 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z992,Z5322,Z992,Z992⟩,⟨(R Z1919 u97 97),(R Z6018 u68 68),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2674,(R Z6798 u68 68),Z2674,Z2674⟩,⟨Z3762,Z7484,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z300,Z4896,Z300,Z300⟩,⟨(R u89 Z1290 89),Z5503,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u98 Z2164 98),(R Z6260 u75 75),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2989,Z6970,Z2989,Z2989⟩⟩,⟨⟨(R u3 Z517 3),Z5093,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1520 32),Z5707,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,Z6426,Z2312,Z2312⟩,⟨Z3152,(R Z7173 u75 75),Z3152,Z3152⟩⟩,⟨⟨Z741,Z5234,Z741,Z741⟩,⟨(R u98 Z1753 98),Z5850,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2437 112),(R Z6724 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,(R Z7369 u75 75),Z3439,Z3439⟩⟩,⟨⟨(R Z1038 u68 68),Z5373,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1988,Z6048,Z1988,Z1988⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z6849 u68 68),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,⟨Z3874,Z7540,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4751,Z7612,(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5420,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2024,Z6118,Z2024,Z2024⟩,⟨Z2833,(R Z6873 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z366,Z4946,Z366,Z366⟩,⟨Z1347,Z5557,Z1347,Z1347⟩,⟨Z2209,Z6314,Z2209,Z2209⟩,⟨Z3032,Z7045,Z3032,Z3032⟩⟩,⟨⟨Z634,Z5144,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5749,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,Z6600,Z2341,Z2341⟩,⟨Z3222,Z7223,Z3222,Z3222⟩⟩,⟨⟨Z883,Z5272,Z883,Z883⟩,⟨Z1828,Z5872,Z1828,Z1828⟩,⟨(R u112 Z2484 112),(R Z6751 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3595,(R Z7396 u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4779,Z7780,(R Z244 u85 85)⟩,⟨Z1193,Z5459,Z1193,Z1193⟩,⟨(R u112 Z2070 112),(R Z6170 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2890 u118 118),(R Z6918 u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z5046,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1430 32),Z5585,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6348,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3068,Z7076,Z3068,Z3068⟩⟩,⟨⟨Z667,Z5184,Z667,Z667⟩,⟨(R u96 Z1607 96),Z5788,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),Z6644,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3261,(R Z7300 u75 75),Z3261,Z3261⟩⟩,⟨⟨(R Z933 u81 81),Z5303,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5970 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2647,(R (R Z6778 u68 68) u75 75),Z2647,Z2647⟩,⟨Z3716,Z7422,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z286,Z4858,Z286,Z286⟩,⟨(R u96 Z1235 96),Z5487,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2131 u97 97),Z6222,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2962,Z6950,Z2962,Z2962⟩⟩,⟨⟨Z500,Z5065,Z500,Z500⟩,⟨(R u21 Z1480 21),Z5671,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2285 112),Z6390,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7104,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z706,Z5217,Z706,Z706⟩,⟨(R u96 Z1651 96),Z5816,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6700,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,(R Z7324 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z1005,Z5330,Z1005,Z1005⟩,⟨Z1924,(R Z6026 u68 68),Z1924,Z1924⟩,⟨(R Z2678 u115 115),(R Z6803 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3829,Z7495,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z310,Z4901,Z310,Z310⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5507,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2169,(R Z6268 u75 75),Z2169,Z2169⟩,⟨Z2993,Z7006,Z2993,Z2993⟩⟩,⟨⟨Z531,Z5101,Z531,Z531⟩,⟨(R u32 Z1531 32),Z5720,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2316,Z6437,Z2316,Z2316⟩,⟨Z3156,(R Z7181 u75 75),Z3156,Z3156⟩⟩,⟨⟨Z748,Z5247,Z748,Z748⟩,⟨(R u98 Z1757 98),Z5856,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u48 Z2461 48),(R Z6729 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3455,(R Z7374 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R u21 Z1044 21),Z5386,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1993,Z6072,Z1993,Z1993⟩,⟨Z2796,(R Z6854 u68 68),Z2796,Z2796⟩,⟨Z3878,Z7545,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34811 ok34811)
