import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31770 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3350935) (lf 7305712385186817523750) (lf 2113540)) (node (lf 11879686315) (lf 6862900447727854010392) (lf 11879686315) (lf 11879686315)) (node (lf 12101460473106039095304) (lf 9372026971011221946454) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925315) (lf 8781280757807751200776) (lf 1925315) (lf 1925315))) (node (node (lf 1216014783430770703) (lf 3342711) (lf 1098989373040967750) (lf 1216014783430770703)) (node (lf 1466419) (lf 6862999529118679597084) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 945844441963970574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 5534689831825006821388) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 100066162573463) (lf 954870333990141982) (lf 100066162573463) (lf 100066162573463)) (node (lf 3825541145) (lf 9371765739143089799212) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 17248337958) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936633724986) (lf 7305676343195658960910) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 122608365592727) (lf 6420169578360718196752) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819325087) (lf 9371873831031705026614) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1126008769299300422) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1062958373643272212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083120300036) (lf 3457353) (lf 15839051814) (lf 9740205152083120300036)) (node (lf 26941189349415) (lf 7822230218754297856024) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410416439435) (lf 891801246032773128) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 9224038644374604775432) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3473789) (lf 1062964974337015882) (lf 9346855575561)) (node (lf 1387141674337476628) (lf 9371783744745506291740) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 16174948557) (lf 747686058761961492) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 1098960781845905420) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280490633) (lf 900827140072210486) (lf 119307280490633) (lf 119307280490633)) (node (lf 67623924949035) (lf 7600959373956556062766) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 945849391041364010) (lf 1777753) (lf 1777753)) (node (lf 1711438235534327868) (lf 9224173755661961019406) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1474732) (lf 7895918111459421437968) (lf 1474732) (lf 1474732)) (node (lf 466977) (lf 8855364999165921312826) (lf 466977) (lf 466977)) (node (lf 6376087631) (lf 1126010968322555978) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 1108019658684809236) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11476787339) (lf 3342675) (lf 115460130095146) (lf 11476787339)) (node (lf 105015105904783) (lf 9371864807339775852568) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629901) (lf 1157516373094875148) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 9224137723566407106568) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 918841536031588368) (lf 1071986467780018258) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 9298113862040845713436) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929206034056162730178) (lf 1125981279361122324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204444672243) (lf 108861046964236) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119857371906186) (lf 981896882039767116) (lf 119857371906186) (lf 119857371906186)) (node (lf 16845856939) (lf 7527091336166825705524) (lf 16845856939) (lf 16845856939)) (node (lf 16711885001) (lf 945853789087875122) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889919) (lf 16375726094) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26940786663433) (lf 7379508356586416799760) (lf 26940786663433) (lf 26940786663433)) (node (lf 2105521) (lf 9298122893429356281928) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 15972966510) (lf 14966972575) (lf 14966972575)) (node (lf 3359007) (lf 9076599807470062682134) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112711552835723) (lf 3539297) (lf 1098993769745367090) (lf 112711552835723)) (node (lf 7583703087) (lf 7822131141761518780444) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 1107974028415385612) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 135249057988616) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 116558702772373) (lf 878300893853155356) (lf 137455463252086) (lf 116558702772373)) (node (lf 105015642742935) (lf 7896044219945569435678) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070630109332) (lf 1107974029086474262) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2039929) (lf 134156257427468) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 1144034165206794330) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 9298113875234985246772) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 945864784204152902) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105597) (lf 7748380189865518874644) (lf 2105597) (lf 2105597))) (node (node (lf 163831125213227) (lf 9372026932528314974224) (lf 163831125213227) (lf 163831125213227)) (node (lf 47834058006599) (lf 8855419053356566134862) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105567) (lf 1108016361022341230) (lf 2105567) (lf 2105567)) (node (lf 3309867) (lf 135249997512726) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1409359877) (lf 3473729) (lf 8781451911086266007590) (lf 1409359877)) (node (lf 15906218155) (lf 8043492068447412797464) (lf 15906218155) (lf 15906218155)) (node (lf 118760746303624) (lf 9372081028500401651824) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911047) (lf 6272532570977943535624) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 3473785) (lf 1098993771087544390) (lf 96217938927759)) (node (lf 168229171806259) (lf 9297969746852769595420) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465169) (lf 17248141326) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 7305577262904345001996) (lf 16846332147) (lf 16846332147))) (node (node (lf 117659959279767) (lf 954870334661230632) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416639145) (lf 8855364991469339918380) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 134151559979046) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067163835) (lf 1062942980077600782) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 270367) (lf 7822122127965194256400) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 9298122883533751631926) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 13557309514) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 1098989369685524500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261177481) (lf 3244363) (lf 137450094542886) (lf 110512261177481)) (node (lf 61026049810447) (lf 7822239225953552613400) (lf 61026049810447) (lf 61026049810447)) (node (lf 8634058123378647646346) (lf 17248092168) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234301610) (lf 1062931984558505992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 3383707) (lf 135253487173706) (lf 44531361898505)) (node (lf 12148170901) (lf 9298059818845317169180) (lf 12148170901) (lf 12148170901)) (node (lf 16174948497) (lf 801729254290505748) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 8781397853597086302220) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7969822190145161560200) (lf 918841538850160698) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107379) (lf 8043708253324154880046) (lf 12685107379) (lf 12685107379)) (node (lf 5973401625) (lf 17248370730) (lf 5973401625) (lf 5973401625)) (node (lf 139104664527037) (lf 1062958373240619022) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 161631296618535) (lf 9371702673355143708688) (lf 161631296618535) (lf 161631296618535)) (node (lf 1564857) (lf 9298113878533520130106) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 17248698450) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 91269531746326) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13624500363) (lf 3359063) (lf 130853293113386) (lf 13624500363)) (node (lf 131404458746023) (lf 9298113859841822457880) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 891801246301208588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 9224173752363426136072) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46731190542357) (lf 1144021517400522768) (lf 9076870056433054236754) (lf 46731190542357)) (node (lf 65424633159703) (lf 9372080982320913285148) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089990970954113218) (lf 801729254424723478) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204310421687) (lf 1062960572129689612) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286173) (lf 981897981551394894) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 7822320306140008218676) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 129754318774322) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 1108015260235644942) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879653543) (lf 9371765723749927010320) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 9372081006510169096264) (lf 1663171) (lf 1663171)) (node (lf 778321) (lf 16510099574) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 9224263832052555104278) (lf 3211559) (lf 3211559)))) (node (node (node (lf 112711552966797) (lf 3285391) (lf 135251876560946) (lf 112711552966797)) (node (lf 7583703081) (lf 9371657643955939688476) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 725162012908371982) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 1108015259832991752) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1237015) (lf 954870333855924252) (lf 137455329968250) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8043708244528061857822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587207) (lf 1157518573862993958) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1108019658147938316) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10551816850933027094542) (lf 5829855753602429288464) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1564735) (lf 9371909858729212428340) (lf 1564735) (lf 1564735)) (node (lf 16846151899) (lf 17248600134) (lf 16846151899) (lf 16846151899)) (node (lf 3195139) (lf 7453250299084138692628) (lf 3195139) (lf 3195139))) (node (node (lf 129205167038635) (lf 6420169582758764707864) (lf 129205167038635) (lf 129205167038635)) (node (lf 118211393167559) (lf 9298239990318203011150) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 137455329034273) (lf 2105565) (lf 2105565)) (node (lf 3359023) (lf 1108015260772515862) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 172037) (lf 3178821) (lf 8781541983078813581350) (lf 172037)) (node (lf 15906250925) (lf 9371657641756916432920) (lf 15906250925) (lf 15906250925)) (node (lf 50033081294923) (lf 725156514947497992) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 1062927586511929352) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198697611) (lf 3244411) (lf 16376184902) (lf 113811198697611)) (node (lf 102266796671155) (lf 7822239228152575868956) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965257) (lf 1157555955648282638) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 1062930885315297292) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107210772) (lf 918841538044854318) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 7600878309163263246382) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068439) (lf 1125991177113255974) (lf 135804653068439) (lf 135804653068439)) (node (lf 138004481663163) (lf 7305712371992677990414) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319071) (lf 9371648630159615164432) (lf 1319071) (lf 1319071)) (node (lf 9371806279240076607646) (lf 9372026953419035902006) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 141303083515978) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 130851816718356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 109962438246537) (lf 3391821) (lf 1062947380003225642) (lf 109962438246537)) (node (lf 97318524510351) (lf 7822257240352062128152) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436448781) (lf 1107974028146950152) (lf 5436448781) (lf 5436448781)) (node (lf 139104396091565) (lf 6272640657369000624136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316511015053) (lf 3539327) (lf 1099009164518998090) (lf 97316511015053)) (node (lf 16443187381) (lf 7896125283639350624284) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157846528083) (lf 10805739540) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982617780) (lf 1062942979943383052) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12550643851) (lf 927851487487967304) (lf 12550643851) (lf 12550643851)) (node (lf 105015911276715) (lf 9150548926545760272430) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 141303620124714) (lf 8120901657) (lf 8120901657)) (node (lf 9445872510601273245884) (lf 8781559984283183562766) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 127005875314855) (lf 9371720687753653223440) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548473) (lf 9371909862027747311674) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 1157555960211685458) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 93468555034646) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3391835) (lf 134156257673258) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 9372026936926361485336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523139655) (lf 945832896219463692) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192058063) (lf 111059801817096) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981046451145187332) (lf 878297595049787416) (lf 1999084) (lf 10182981046451145187332)) (node (lf 101717107859607) (lf 7600842271570151194654) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 909815645481811990) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 115458116829196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958028) (lf 963886881576763476) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107757) (lf 9371846808334429126708) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 134152365285426) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099197104318) (lf 1126034056791670798) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879653513) (lf 7527172381168909221904) (lf 11879653513) (lf 11879653513)) (node (lf 5167980549) (lf 9298122895628379537484) (lf 5167980549) (lf 5167980549)) (node (lf 761889) (lf 130857722454126) (lf 761889) (lf 761889)) (node (lf 3326247) (lf 9076707893861119770646) (lf 3326247) (lf 3326247)))) (node (node (node (lf 918828892453707914) (lf 3441009) (lf 1108015262651564082) (lf 918828892453707914)) (node (lf 11879702673) (lf 8855211860285916020764) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 765700456868823054) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577380161132323012656) (lf 1108019657879502856) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47832447049751) (lf 1135014318951071772) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9372080983420424912926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 891803996489564198) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315055288) (lf 6567707501054132387854) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86441664369572614550765582) (lf 6862873421732043227152) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 7822257256844736544822) (lf 8523341883) (lf 8523341883)) (node (lf 16846119115) (lf 1071965573770756166) (lf 16846119115) (lf 16846119115)) (node (lf 3260675) (lf 9224137730163476873236) (lf 3260675) (lf 3260675))) (node (node (lf 1053944579064430763) (lf 7526974227183351070744) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1035945575462789314) (lf 9298122900026426048596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1777825) (lf 5239505895649074839560) (lf 1777825) (lf 1777825)) (node (lf 3277107) (lf 1126034057328541718) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 22541666164741) (lf 3227975) (lf 115459861659686) (lf 22541666164741)) (node (lf 15906218125) (lf 7600842268271616311320) (lf 15906218125) (lf 15906218125)) (node (lf 181425459019851) (lf 725162012505718792) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726091) (lf 9224011622776840503304) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837190414786698) (lf 3375485) (lf 1126029662503256134) (lf 927837190414786698)) (node (lf 133053390700723) (lf 7600896313666168111132) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448521) (lf 1157560353694859278) (lf 14027448521) (lf 14027448521)) (node (lf 16309182643) (lf 6567716507153875517452) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462613) (lf 878301994975412276) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 7600896323561772761134) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 891806195512819754) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034554964132026) (lf 1062947378124177422) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12148121769) (lf 6862900443329807499280) (lf 12148121769) (lf 12148121769)) (node (lf 499769) (lf 7822338323837052616762) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 134153975636042) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 1071986463619268628) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1155211) (lf 3195219) (lf 1098987172138631210) (lf 1155211)) (node (lf 131403519221903) (lf 7822338305145354944536) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629963) (lf 1157506477490077708) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399415980) (lf 7453250292487068925960) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 97316510998665) (lf 878296495001272336) (lf 130855977467986) (lf 97316510998665)) (node (lf 16443154581) (lf 7896134290838605381660) (lf 16443154581) (lf 16443154581)) (node (lf 185823505596499) (lf 134150350970900) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 8781451896792614846476) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14698143883) (lf 1135017070347386952) (lf 14698143883) (lf 14698143883)) (node (lf 16845889723) (lf 9150666020136072118318) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1157562554597195818) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 8781596013080202592270) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 126455515512999) (lf 7600842263873569800208) (lf 126455515512999) (lf 126455515512999)) (node (lf 1515697) (lf 8855365006862502707272) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 1157560358258262098) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 9076563778673043652630) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9887797121270329483268) (lf 3408225) (lf 108863597101106) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 6420178592157042720796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 141303083008012) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485263) (lf 115457848393736) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 135255903092846) (lf 117108525703317)) (node (lf 135802505322675) (lf 7600869293167915466782) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 10805755926) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372063017957968232630) (lf 16375709708) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14832345237) (lf 1144030866671910996) (lf 14832345237) (lf 14832345237)) (node (lf 12685107357) (lf 9298077846437966217268) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 1157562555134066738) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 82473304375316) (lf 1056893) (lf 1056893))) (node (node (lf 32438747504683) (lf 7600977371862391160848) (lf 32438747504683) (lf 32438747504683)) (node (lf 630789) (lf 8855401038958056620110) (lf 630789) (lf 630789)) (node (lf 106390194915959185433296928) (lf 135255768965238) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 1098993767866318870) (lf 3522857) (lf 3522857)))) (node (node (node (lf 43432789811215) (lf 3228023) (lf 1126034059207589938) (lf 43432789811215)) (node (lf 16174686381) (lf 7600842270470639566876) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 891790796242821134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107185) (lf 78074720927756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615985504407) (lf 878304192522305566) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 9372026945722454507560) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 945847192018108454) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 8781325797102559870990) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12819095695) (lf 7895891089861657165840) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 9298077847537477845046) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 141303620354118) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 1098976175545794580) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 8043483061248158040088) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 9372026969911710318676) (lf 5973286983) (lf 5973286983)) (node (lf 1925351) (lf 6567671468958578475016) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 7453250308979743342630) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1597579) (lf 3375425) (lf 7453286337776762372134) (lf 1597579)) (node (lf 97318390292621) (lf 7600770210677578252312) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761216090310) (lf 9372081014206750490710) (lf 118761216090310) (lf 118761216090310)) (node (lf 1990851) (lf 1098955284019249160) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 3408249) (lf 9224281872839343685702) (lf 87420906365067)) (node (lf 32439284441139) (lf 7379508363183486566428) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 1157540562485264398) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731607728) (lf 6124985642184786214924) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117658348617879) (lf 963877533244899358) (lf 117658348617879) (lf 117658348617879)) (node (lf 8120639529) (lf 7527109346167288709164) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 141303083221030) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204713140467) (lf 7453250295785603809294) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 122608365592719) (lf 6862891436130552741904) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 9298113876334496874550) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 1157562556476244038) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 1098987170662236180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083657170948) (lf 3490121) (lf 130853024677926) (lf 9740205152083657170948)) (node (lf 26941189349391) (lf 7896017195049270280216) (lf 26941189349391) (lf 26941189349391)) (node (lf 8634058124478226456770) (lf 909815644542287880) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250187) (lf 6124994647185017716744) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854093) (lf 3506557) (lf 15839346762) (lf 26939175854093)) (node (lf 12416622771) (lf 7527172387765978988572) (lf 12416622771) (lf 12416622771)) (node (lf 14027432081) (lf 1157516373631746068) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 9224047653772882788364) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6789122479188201341064) (lf 954870335600754742) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11585104751533025091634) (lf 8855337970971087274030) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401685) (lf 1157540564364312618) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245805) (lf 7453376396575170412558) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1368103) (lf 8043492064049366286352) (lf 1368103) (lf 1368103)) (node (lf 401441) (lf 9298086856935755857978) (lf 401441) (lf 401441)) (node (lf 8523604059) (lf 1126010966175072330) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13624270987) (lf 3391829) (lf 1062964972189532202) (lf 13624270987)) (node (lf 131404458746027) (lf 7896134288639582126104) (lf 131404458746027) (lf 131404458746027)) (node (lf 1062970472298815690) (lf 765700456734605324) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574799) (lf 7453286321284087955464) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 927848735286345744) (lf 134156258000978) (lf 1220629)) (node (lf 30239992635415) (lf 9371900838335818137628) (lf 30239992635415) (lf 30239992635415)) (node (lf 981902380739748034) (lf 747686058896179222) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905775538359) (lf 1062958373106401292) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 119859250970780) (lf 1135019269370642508) (lf 119859250970780) (lf 119859250970780)) (node (lf 9224227824150620029098) (lf 7822239241346715402292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 1157540564901183538) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824415) (lf 135249460641806) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10920724719606218145800) (lf 9371756716550672252944) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 2105505) (lf 9371909869724328706120) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 17248927854) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 9224173760060007530518) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95118293082253) (lf 3211631) (lf 15839150130) (lf 95118293082253)) (node (lf 3288702993) (lf 7895918118056491204636) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967695) (lf 1157560353560641548) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 137448081276936) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116560313385109) (lf 878304192388087836) (lf 134156392431726) (lf 116560313385109)) (node (lf 135802505322663) (lf 7600959365160463040542) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 1157560354231730198) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259286072) (lf 1108015260101427212) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8117414157133615890572) (lf 1144046259834699888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684992669) (lf 9371900851529957670964) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 1157540566243360838) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105593) (lf 91269397528596) (lf 2105593) (lf 2105593))) (node (node (lf 163831125229611) (lf 9372080975723843518480) (lf 163831125229611) (lf 163831125229611)) (node (lf 179225630408775) (lf 9298140911126400680014) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826977) (lf 1157560360137310318) (lf 1826977) (lf 1826977)) (node (lf 3326251) (lf 137449020801046) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 73733) (lf 3506497) (lf 7453376409769309945894) (lf 73733)) (node (lf 103915460059277) (lf 8855148807692109463576) (lf 103915460059277) (lf 103915460059277)) (node (lf 972891882211819656) (lf 9372081032898448162936) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911015) (lf 7453124191697502322696) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 3506553) (lf 9224317901636362715206) (lf 113810124972175)) (node (lf 102816619602099) (lf 6863008536317934354460) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448841) (lf 129753177767950) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 7453151215494289850380) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 954870334929666092) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9372026947921477763116) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 141303620091942) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 8781415869095107444750) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270365) (lf 7895909104260166680592) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 9371909859828724056118) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 17248632906) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 9224281845351552991252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261243017) (lf 3260747) (lf 1071986464827228198) (lf 110512261243017)) (node (lf 61026049777679) (lf 7896026202248525037592) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634058124478159274122) (lf 1071945231127920648) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 8781325793804024987656) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82208726765350394861289480) (lf 3408255) (lf 137452510462026) (lf 82208726765350394861289480)) (node (lf 16443154611) (lf 9371846795140289593372) (lf 16443154611) (lf 16443154611)) (node (lf 8855378520966094717072) (lf 891801246838079508) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863540) (lf 9076545758776975998988) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10671595659) (lf 927848738104918074) (lf 10671595659) (lf 10671595659)) (node (lf 138001394393267) (lf 9150512897748741242926) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 129753781903402) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345131196) (lf 9224263827654508593166) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 161631833489447) (lf 6420241635954756255760) (lf 161631833489447) (lf 161631833489447)) (node (lf 1564849) (lf 9371900854828492554298) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 129756465610785) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 8781397859094644441110) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155085) (lf 3424599) (lf 16375955498) (lf 1155085)) (node (lf 131403384938639) (lf 9371900836136794882072) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 909815644810723340) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648379043718479918) (lf 7453376393276635529224) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46732801155093) (lf 878287699444989976) (lf 9224444009022999085138) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 7527046288075924013086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1157522970835828758) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 8781559983183671934988) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 51129237020685) (lf 1080977173353726030) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107771) (lf 7896107282434980642868) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 141303083319346) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310388927) (lf 1126029658745159694) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416524455) (lf 7527109330774125920272) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 8043735291414593568844) (lf 1728707) (lf 1728707)) (node (lf 778273) (lf 17248993398) (lf 778273) (lf 778273)) (node (lf 3227943) (lf 111060741341206) (lf 3227943) (lf 3227943)))) (node (node (node (lf 774704907479523466) (lf 3309935) (lf 137450899849266) (lf 774704907479523466)) (node (lf 7583703057) (lf 7379472334386467536924) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 1157507577135939598) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 1126029658342506504) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 30238650343447) (lf 963877533110681628) (lf 1126035162611531894) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9371873817837565493278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 801732003941990438) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554745) (lf 1126034056657453068) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960966121102950414) (lf 6346364587667236257808) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4228341815) (lf 9371927873127721943092) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 129755660951622) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 93468420816916) (lf 3219847) (lf 3219847))) (node (node (lf 102816082649227) (lf 6641530511643681980440) (lf 102816082649227) (lf 102816082649227)) (node (lf 8486466157489772093634) (lf 9372062995410194464846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810593) (lf 137455329091706) (lf 1810593) (lf 1810593)) (node (lf 3162419) (lf 1126029659282030614) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1122313) (lf 3342661) (lf 9076689888258703278118) (lf 1122313)) (node (lf 130304007577741) (lf 6715371531134182948888) (lf 130304007577741) (lf 130304007577741)) (node (lf 1486237360290627659) (lf 1157502079175065608) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1108016365720617126) (lf 8781289765007005958152) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 113811198828687) (lf 3277179) (lf 135253218738246) (lf 113811198828687)) (node (lf 1089973376620331187) (lf 9371765730346996776988) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436416017) (lf 134151224279054) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 1098959682334261260) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107210760) (lf 927848737299611694) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 7896026214343152943150) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1157562554328760358) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501134042) (lf 7453286324582622838798) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319069) (lf 6346391609265000529936) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 9372062982216054931510) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 1071967772794011722) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 16375775252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 109962438312073) (lf 3539277) (lf 8781451913285289263146) (lf 109962438312073)) (node (lf 131403519221931) (lf 7822320290746845429784) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249052440094493458444) (lf 1125988426656464904) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507057627309) (lf 7748380183268449107976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059469) (lf 878285499884830736) (lf 1108019662308687946) (lf 114908697059469)) (node (lf 134702591025301) (lf 8043699236229295472668) (lf 134702591025301) (lf 134702591025301)) (node (lf 1522266157846528083) (lf 17248190484) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 7453286323483111211020) (lf 2023543) (lf 2023543))) (node (node (lf 14698127499) (lf 954873085252239432) (lf 14698127499) (lf 14698127499)) (node (lf 12819325107) (lf 9371909855430677545006) (lf 12819325107) (lf 12819325107)) (node (lf 14564384981) (lf 1107978977626996778) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 1098989369282871310) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 6715398548333900709904) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548465) (lf 9372026955618059157562) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 134154512121889) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 1062942980614471702) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3490139) (lf 1108015262114693162) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 9372080980121890029592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556295) (lf 10805673996) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735759) (lf 1062960571861254152) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981059645284720644) (lf 878304192119652376) (lf 16510713974) (lf 10182981059645284720644)) (node (lf 135802102669479) (lf 8043564129339985739806) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 1157536164975558678) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805189939383) (lf 9224317869750525509644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736230924) (lf 981901280086278228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 7822338320538517733428) (lf 8389107741) (lf 8389107741)) (node (lf 12765696389844770185298) (lf 141303620190258) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445881518900173848766) (lf 9224480000436622770190) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12416524425) (lf 7600959357463881646096) (lf 12416524425) (lf 12416524425)) (node (lf 696393) (lf 9298140910026889052236) (lf 696393) (lf 696393)) (node (lf 729169) (lf 141303218012270) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 115458787917846) (lf 3424553) (lf 3424553)))) (node (node (node (lf 918828892453732493) (lf 3457393) (lf 1099009162908385330) (lf 918828892453732493)) (node (lf 16174686383) (lf 9371720694350722990108) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 1157518572252381198) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323012656) (lf 1126034056389017608) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1252030385236410391) (lf 1144021518205829148) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 9076653868811560468630) (lf 7600842277067709333544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003799) (lf 1157533967026012198) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410180837560) (lf 81373390077966) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10671546511) (lf 7526956208386795044880) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 9371783759039157452854) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 1157555959406379078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 7453286327881157722132) (lf 3293443) (lf 3293443))) (node (node (lf 1053937981860438154) (lf 7600761203478323494936) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1035945575865442498) (lf 9371909876321398472788) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2105553) (lf 5460866824533992112136) (lf 2105553) (lf 2105553)) (node (lf 3309875) (lf 9224480004834669281302) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 22541666230281) (lf 3260743) (lf 8781596026274342125606) (lf 22541666230281)) (node (lf 130304812884109) (lf 9371729699350954491928) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410416455883) (lf 747686057956655112) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 6567707497755597504520) (lf 15906726059) (lf 15906726059))) (node (node (lf 927837191354318991) (lf 3391869) (lf 9224444002425929318470) (lf 927837191354318991)) (node (lf 1482805) (lf 7822257242551085383708) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 1125977980826238990) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 7453160222693544607756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507029) (lf 900827139937992756) (lf 119307280507029) (lf 119307280507029)) (node (lf 1531963) (lf 7896044228741662457902) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 909820594022334506) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298289549712696230074) (lf 8781451897892126474254) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12081004712) (lf 7379409277394614468624) (lf 12081004712) (lf 12081004712)) (node (lf 499761) (lf 9371864826031473524794) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 141303620386890) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 1108015260638298132) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11476770955) (lf 3227987) (lf 9224263843047671382058) (lf 11476770955)) (node (lf 105015105904807) (lf 7896125281440327368728) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793849485) (lf 725162012774154252) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080994218401956012) (lf 7748398197666958622728) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 114908697043081) (lf 878297594512916496) (lf 16376283218) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 9371873816738053865500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120410953392339) (lf 1107974028952256532) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 1098976175008923660) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14698373279) (lf 1144024269602144328) (lf 14698373279) (lf 14698373279)) (node (lf 12550824107) (lf 9298239972726016966702) (lf 12550824107) (lf 12550824107)) (node (lf 14564368585) (lf 891810593559330866) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186097745982) (lf 9224317870850037137422) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 126456052383911) (lf 8043564121643404345360) (lf 126456052383911) (lf 126456052383911)) (node (lf 1515681) (lf 9298086864632337252424) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 1933473) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 97866601611286) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9887797121271134789636) (lf 3440993) (lf 111062620389426) (lf 9887797121271134789636)) (node (lf 3288719405) (lf 7379409283991684235292) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 1071945231396356108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407411798191) (lf 15838806024) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 117110136316053) (lf 963877532842246168) (lf 137454926381166) (lf 117110136316053)) (node (lf 100617327796375) (lf 7822230222052832739358) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 17248206870) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 135249326424076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12684861581) (lf 1135024766928781398) (lf 12684861581) (lf 12684861581)) (node (lf 16980091067) (lf 9371864822732938641460) (lf 16980091067) (lf 16980091067)) (node (lf 14832853203) (lf 909835981346619425) (lf 14832853203) (lf 14832853203)) (node (lf 1056889) (lf 8781325800401094754324) (lf 1056889) (lf 1056889))) (node (node (lf 1342104577880981547) (lf 8043708236831480463376) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 696325) (lf 9150548944137946316878) (lf 696325) (lf 696325)) (node (lf 1827037) (lf 141303754883190) (lf 1827037) (lf 1827037)) (node (lf 3195179) (lf 15838920726) (lf 3195179) (lf 3195179)))) (node (node (node (lf 43433863553039) (lf 3252619) (lf 7748542346939895201862) (lf 43433863553039)) (node (lf 11879653521) (lf 7895990175650529263644) (lf 11879653521) (lf 11879653521)) (node (lf 8781587041621250719886) (lf 891801246435426318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191877809) (lf 1062927586780364812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171548823) (lf 900827138461597726) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639543) (lf 9372080988917983051816) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 1157540564095877158) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 7453232281387094294542) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14966579343) (lf 9371630615761105649680) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 9371864823832450269238) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 1107994370789785670) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 9224173758960495902740) (lf 3416479) (lf 3416479))) (node (node (lf 26941055131661) (lf 6346391613663047041048) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528713) (lf 9372081013107238862932) (lf 4899528713) (lf 4899528713)) (node (lf 1990887) (lf 7453115184498247565320) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 7748398214159633039398) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1589386) (lf 3408193) (lf 7748434242956652068902) (lf 1589386)) (node (lf 12684992683) (lf 7822131139562495524888) (lf 12684992683) (lf 12684992683)) (node (lf 972891882211819656) (lf 9372026973210245202010) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 133056612319426) (lf 9076428662987640897544) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 96216999387275) (lf 3424633) (lf 115462009143366) (lf 96216999387275)) (node (lf 168228903354419) (lf 7527082315773431414812) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465225) (lf 9529729038) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011597390000) (lf 6272559594774731063308) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117659959230615) (lf 981891931754414110) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639513) (lf 7527172396562072010796) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 1071947981584711718) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067229403) (lf 7748398200965493506062) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 8191210140627843072142) (lf 7379400270195359711248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 9371900852629469298742) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 945866983227408458) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 111060607123476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001391241) (lf 3539273) (lf 16375922726) (lf 92919001391241)) (node (lf 25841409253391) (lf 9371756720948718764056) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043708269824413548682) (lf 945844441561317384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250155) (lf 7453160220494521352200) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898509) (lf 3539325) (lf 130855440597066) (lf 44531361898509)) (node (lf 101716973740181) (lf 7822320292945868685340) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948553) (lf 765700457271476244) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 6272640659568023879692) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7969822190145161576596) (lf 963877534855512118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751533025091626) (lf 9371846805035894243374) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973401673) (lf 11408850977) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180253) (lf 7748524301755060109326) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 30239724216359) (lf 9297870661063897497616) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 9371873833230728282170) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 1157562556744679498) (lf 6376087583) (lf 6376087583)) (node (lf 3227927) (lf 7453232285785140805654) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1400971) (lf 3424597) (lf 1098993769208496170) (lf 1400971)) (node (lf 131403384971407) (lf 7896161310237346398232) (lf 131403384971407) (lf 131403384971407)) (node (lf 990906280989769868) (lf 801729253753634828) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574767) (lf 97865662087176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15944596496389) (lf 963877532305375248) (lf 1108015264799047762) (lf 15944596496389)) (node (lf 65424633258023) (lf 9372026939125384740892) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089988771796639938) (lf 1157516373765963798) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204444672183) (lf 1098987170125365260) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119859250954378) (lf 1144026468625399884) (lf 119859250954378) (lf 119859250954378)) (node (lf 1548349) (lf 7896026217641687826484) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 11946696754) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 137448483930126) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10920724719606218145800) (lf 7600878292670588829712) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445588753034933305504) (lf 9371927884122838220872) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 1999009) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 108861718052886) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112710479126669) (lf 3244399) (lf 130853829984306) (lf 112710479126669)) (node (lf 7583703085) (lf 8855148809891132719132) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 1125988426924900364) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 1071986462813962248) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116560313417877) (lf 900827138327379996) (lf 1108016366055506030) (lf 116560313417877)) (node (lf 135802505322647) (lf 7600977379558972555294) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269854716052) (lf 1125988427595989014) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 13872528070710259286072) (lf 1126029658610941964) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 8043744285419708792884) (lf 16980091053) (lf 16980091053)) (node (lf 14967070931) (lf 13288128545) (lf 14967070931) (lf 14967070931)) (node (lf 2105585) (lf 8781397857995132813332) (lf 2105585) (lf 2105585))) (node (node (lf 102816082665643) (lf 5829873772398985314328) (lf 102816082665643) (lf 102816082665643)) (node (lf 179226167279687) (lf 9371927887421373104206) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810649) (lf 1126030756914511905) (lf 1810649) (lf 1810649)) (node (lf 3391789) (lf 1071986463753486358) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1409392645) (lf 3522881) (lf 7748524314949199642662) (lf 1409392645)) (node (lf 130303739125901) (lf 9150296712871999160344) (lf 130303739125901) (lf 130303739125901)) (node (lf 118761216090248) (lf 88520216551438) (lf 118761216090248) (lf 118761216090248)) (node (lf 16577781959) (lf 7748272096877392019464) (lf 16577781959) (lf 16577781959))) (node (node (lf 113811198713999) (lf 3187075) (lf 15839313990) (lf 113811198713999)) (node (lf 133603213615283) (lf 7379517370382741323804) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965261) (lf 141303083024398) (lf 7583965261) (lf 7583965261)) (node (lf 16443662515) (lf 7748299120674179547148) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 878301994572759086) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 9372080991117006307372) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 1107976778603741222) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578791643) (lf 9076563774274997141518) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 270361) (lf 8043483056850111528976) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 9150566945342316298294) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 129755929387082) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 115458653700116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92369178460297) (lf 3293515) (lf 7748434245155675324458) (lf 92369178460297)) (node (lf 91277957943850287122137102) (lf 9150404799263056248856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 134151224229896) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1098960781577469960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82209907429036952849055752) (lf 3441023) (lf 134156257935434) (lf 82209907429036952849055752)) (node (lf 134702322573461) (lf 7600977378459460927516) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 909815645347594260) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 6567806579146423091212) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12550660253) (lf 954870335869190202) (lf 12550660253) (lf 12550660253)) (node (lf 12685107371) (lf 9298086850338686091310) (lf 12685107371) (lf 12685107371)) (node (lf 5973385241) (lf 1071950180607967274) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 7748542316153569624078) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 161631833538599) (lf 7379472327789397770256) (lf 161631833538599) (lf 161631833538599)) (node (lf 1564833) (lf 8043744288718243676218) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 141303083581522) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 9076545764274534137878) (lf 3408153) (lf 3408153)))) (node (node (node (lf 15944059559941) (lf 3473751) (lf 135251339690026) (lf 15944059559941)) (node (lf 131404458745999) (lf 8043744270026546003992) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472298815628) (lf 945832893064945676) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1648386740299874350) (lf 108860778528776) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801187861) (lf 878288798956634136) (lf 1108019662845558866) (lf 46732801187861)) (node (lf 101717107957927) (lf 6715398556030482104350) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933397) (lf 891801246972297238) (lf 5704933397) (lf 5704933397)) (node (lf 140204310323415) (lf 1098989369148653580) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164982626875768844) (lf 1135020368882270286) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4094074909) (lf 8043681235024925491252) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 1071954578654478386) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204310257855) (lf 1099009160492466190) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11342766217) (lf 7822257235954015617040) (lf 11342766217) (lf 11342766217)) (node (lf 5704884297) (lf 9298113888429124780108) (lf 5704884297) (lf 5704884297)) (node (lf 761945) (lf 17249026170) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 8781559988681230073878) (lf 3260711) (lf 3260711)))) (node (node (node (lf 918820095555379338) (lf 3342703) (lf 1071986465632534578) (lf 918820095555379338)) (node (lf 11879702701) (lf 7600833263271384809500) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 747686058359308302) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 1099009160089813000) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47830836387863) (lf 981891931620196380) (lf 1126034063234121838) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9298113863140357341214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470535) (lf 1157522971909570598) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058410315284664) (lf 9224479999337111142412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551960982613844549654) (lf 6420151563962208682000) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4228341807) (lf 9372026952319524274228) (lf 4228341807) (lf 4228341807)) (node (lf 14698569931) (lf 141303083483206) (lf 14698569931) (lf 14698569931)) (node (lf 3227907) (lf 1062942980480253972) (lf 3227907) (lf 3227907))) (node (node (lf 129205167055019) (lf 6862891440528599253016) (lf 129205167055019) (lf 129205167055019)) (node (lf 963883583378350274) (lf 9372081009808703979598) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1777873) (lf 141304023384186) (lf 1777873) (lf 1777873)) (node (lf 3195187) (lf 9076870023447705403414) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 13745036271621) (lf 3162439) (lf 111061815083046) (lf 13745036271621)) (node (lf 12684992653) (lf 7527046284777389129752) (lf 12684992653) (lf 12684992653)) (node (lf 181424653697099) (lf 725157614459142152) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040960235) (lf 1098956383530893320) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206245908618) (lf 3309947) (lf 137452242026566) (lf 783713206245908618)) (node (lf 133053122248883) (lf 7379535384781250838556) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965201) (lf 141303619895310) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 9224038646573628030988) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107194376) (lf 954870335063883822) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 9150404811357684154414) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 801734202965245994) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501134010) (lf 7748434229762512535566) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319065) (lf 6420178585559972954128) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 9372080996614564446262) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 1157555959674814538) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 135249863294996) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900812294652559497) (lf 3440975) (lf 108863060230186) (lf 900812294652559497)) (node (lf 97318524477583) (lf 9298059816646293913624) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 725157614727577612) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 91268592222216) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316511015049) (lf 878287698908119056) (lf 1126034060818202698) (lf 97316511015049)) (node (lf 12685058197) (lf 9298077833243826683932) (lf 12685058197) (lf 12685058197)) (node (lf 185823237144659) (lf 129753177817108) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 7748434228663000907788) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14698373277) (lf 963880284506996808) (lf 14698373277) (lf 14698373277)) (node (lf 138001528610995) (lf 8855419035764380090414) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384969) (lf 1157560355573907498) (lf 14564384969) (lf 14564384969)) (node (lf 69827243729007) (lf 9224281842053018107918) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 100067236446375) (lf 7379481334988652527632) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548449) (lf 9298077857433082495048) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 134154512769106) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 8781415873493153955862) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 9076870034442821681194) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 6198817663272125448220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 43435743043599) (lf 17248124940) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735727) (lf 1098989368880218120) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182981059645553156100) (lf 900827138058944536) (lf 16779149434) (lf 10182981059645553156100)) (node (lf 105015642841255) (lf 8855220868584682405918) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206611) (lf 945844442500841494) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968363734) (lf 15838838796) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10537312397) (lf 1117009268907638868) (lf 10537312397) (lf 10537312397)) (node (lf 12685107381) (lf 7896125296833490157620) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844770185290) (lf 1107983375673507890) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2105473) (lf 6272568606372032331796) (lf 2105473) (lf 2105473))) (node (node (lf 828759099802173576) (lf 7822320286348798918672) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 598021) (lf 9372081008709192351820) (lf 598021) (lf 598021)) (node (lf 729121) (lf 17248977132) (lf 729121) (lf 729121)) (node (lf 3457321) (lf 1062964970847354902) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1171471) (lf 3482023) (lf 9076870038840868192306) (lf 1171471)) (node (lf 11879686313) (lf 7379481341585722294300) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491791) (lf 801729253887852558) (lf 131406606491791) (lf 131406606491791)) (node (lf 1657395039200477232) (lf 7453124193896525578252) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1252047979033067543) (lf 878296495940796446) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1515577) (lf 7896026211044618059816) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 909818394999078950) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 9224038647673139658766) (lf 2056315) (lf 2056315))) (node (node (lf 12819095703) (lf 7600743184681767469072) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 7822320307239519846454) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 134153707462726) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 7748434233061047418900) (lf 3318163) (lf 3318163))) (node (node (lf 1053944578930204810) (lf 7822122132363240767512) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1646665) (lf 9298140914424935563348) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 6124949611188743929864) (lf 1712289) (lf 1712289)) (node (lf 3326259) (lf 6567806593440074252326) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 40133852274697) (lf 3293511) (lf 1098993768940060710) (lf 40133852274697)) (node (lf 8707709976289488486540) (lf 7379508360984463310872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113813212455051) (lf 765700456466169864) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846282987) (lf 7453151213295266594824) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837191354310794) (lf 3416479) (lf 1126034060549767238) (lf 927837191354310794)) (node (lf 31339638579221) (lf 7896044218846057807900) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448465) (lf 1157562552718147598) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 82472767504396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119307280507017) (lf 918841538447507508) (lf 119307280507017) (lf 119307280507017)) (node (lf 33539064487979) (lf 8855274920576303972398) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002144061472918) (lf 909820591874850858) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372076526007534436538) (lf 1098976175143141390) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1409192) (lf 7526983229984559317008) (lf 1409192) (lf 1409192)) (node (lf 499745) (lf 7896134307331279798330) (lf 499745) (lf 499745)) (node (lf 1826911) (lf 1107996569813041226) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 9076870022348193775636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624254603) (lf 3277139) (lf 111062083518506) (lf 13624254603)) (node (lf 96218744414351) (lf 8043699234030272217112) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1157507577001721868) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 93467615510536) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7674638256168252850316) (lf 878304191582781456) (lf 135254024044626) (lf 7674638256168252850316)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 133605092925651) (lf 1125981278890631188) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684412239320891446) (lf 9076599801972504543244) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14698373259) (lf 954875284275494988) (lf 14698373259) (lf 14698373259)) (node (lf 138001260109995) (lf 9372062977818008420398) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885013) (lf 1157533967831318578) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711701987074490430) (lf 15838855182) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 126456052433063) (lf 8855220860888101011472) (lf 126456052433063) (lf 126456052433063)) (node (lf 2105529) (lf 9371873840927309676616) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 2105580) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 1062947378661048342) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95117487743115) (lf 3490145) (lf 1098989371698790450) (lf 95117487743115)) (node (lf 3288719401) (lf 7526983236581629083676) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 134151224262668) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452495) (lf 130851011411976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 1144021517937393688) (lf 16510779510) (lf 117110136348821)) (node (lf 135801968418983) (lf 7600878300367170224158) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269854716114) (lf 1071945232067444758) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957162926262) (lf 137448349712396) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14832345229) (lf 1144031966183538774) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 7822347327737772490804) (lf 12685058221) (lf 12685058221)) (node (lf 14832853195) (lf 909835987185123398) (lf 14832853195) (lf 14832853195)) (node (lf 1056881) (lf 9224047658170929299476) (lf 1056881) (lf 1056881))) (node (node (lf 1342104577880981547) (lf 9371873810140984098832) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1459212463857270788) (lf 9298122896727891165262) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1827033) (lf 137454792163361) (lf 1827033) (lf 1827033)) (node (lf 3244331) (lf 130851950936086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 43433863667727) (lf 3277175) (lf 111063962566726) (lf 43433863667727)) (node (lf 16174686377) (lf 8855220867485170778140) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 909815644944941070) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837136) (lf 1098956383799328780) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118209782161559) (lf 918841536971112478) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 11140382753) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243499579) (lf 7748380186566983991310) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14966841503) (lf 5829873768000938803216) (lf 14966841503) (lf 14966841503)) (node (lf 12819325111) (lf 7896134305132256542774) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 1157560357452955718) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 7453376399873705295892) (lf 3449251) (lf 3449251))) (node (node (lf 33538124898317) (lf 6420178589958019465240) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436416009) (lf 9298140915524447191126) (lf 5436416009) (lf 5436416009)) (node (lf 1892547) (lf 76974940848136) (lf 1892547) (lf 1892547)) (node (lf 3473723) (lf 93469628776486) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 872488965) (lf 3440961) (lf 97867675353126) (lf 872488965)) (node (lf 11611234445) (lf 7895918115857467949080) (lf 11611234445) (lf 11611234445)) (node (lf 114362699792520) (lf 9372063014101892137072) (lf 114362699792520) (lf 114362699792520)) (node (lf 16577847527) (lf 9224002615577585745928) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431691) (lf 3449251) (lf 1062964974068580422) (lf 113809185431691)) (node (lf 168229171789875) (lf 7822230220953321111580) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965263) (lf 10805690382) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 6567707499954620760076) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419859607) (lf 1144021518340046878) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 7600977387255553949740) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 1157555957258895398) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067229371) (lf 93468018163726) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1318945) (lf 7600761199080276983824) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 8855401025763917086774) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1157540566511796298) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 1062960572666560532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187435657) (lf 3195211) (lf 135251071254566) (lf 110511187435657)) (node (lf 61026049810471) (lf 7527091320773662916632) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 10805641224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 82472499068936) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 3359103) (lf 16376217674) (lf 26939175854089)) (node (lf 12685058227) (lf 7896107269240841109532) (lf 12685058227) (lf 12685058227)) (node (lf 14027399313) (lf 1157518572655034388) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 91268860657676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822190145161576584) (lf 1144021519950659638) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916399648939) (lf 7896134300734210031662) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901719) (lf 11409825834) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180221) (lf 108861181181966) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1324087980348211239) (lf 6715371526736136437776) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564861) (lf 7896161328929044070458) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 14094180434) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 7748380190965030502422) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1663115) (lf 3539285) (lf 15839084586) (lf 1663115)) (node (lf 105015105872015) (lf 8043735262827291246616) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027697804) (lf 1157522970164740108) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856700463) (lf 1098976174740488200) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004497941) (lf 1135014318145765392) (lf 1099009165055869010) (lf 29139004497941)) (node (lf 65424633258007) (lf 9372062967922403770396) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089990970819895490) (lf 765700457405693974) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775308983) (lf 111060070252556) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119859250970762) (lf 963883583041880142) (lf 119859250970762) (lf 119859250970762)) (node (lf 4094124085) (lf 9371765743541136310324) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 17248436274) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578693311) (lf 134156257443854) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1333096279248805896) (lf 7896026197850478526480) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1630403) (lf 9372026963314640552008) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 2105588) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 8781541974282720559126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112711552868493) (lf 3260783) (lf 16376021042) (lf 112711552868493)) (node (lf 3288670225) (lf 9150296715071022415900) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 725160913396727822) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 134156257394696) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087519273109) (lf 927848736091652124) (lf 135256306712694) (lf 954862087519273109)) (node (lf 135801968320663) (lf 7896134291938117009438) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 765703206922960934) (lf 1761367) (lf 1761367)) (node (lf 1693423836756377656) (lf 9224443970540092112908) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 52228882882575) (lf 5756068777307456864272) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091037) (lf 9298122882434240004148) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 13288874054) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162371) (lf 1098969578475929620) (lf 3162371) (lf 3162371))) (node (node (lf 96218878664843) (lf 6346382606463792283672) (lf 96218878664843) (lf 96218878664843)) (node (lf 179226167328839) (lf 9150666037728258162766) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810641) (lf 1157562559160598638) (lf 1810641) (lf 1810641)) (node (lf 3457325) (lf 134156257509398) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 106501) (lf 3547567) (lf 108862791794726) (lf 106501)) (node (lf 11879686285) (lf 9297870665461944008728) (lf 11879686285) (lf 11879686285)) (node (lf 1663051) (lf 91270270689318) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 78074452492296) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 3219847) (lf 130855172161606) (lf 96217938911371)) (node (lf 133603213631667) (lf 7527091322972686172188) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 1071945231530573838) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 81373255860236) (lf 16846348531) (lf 16846348531))) (node (node (lf 31337759301653) (lf 900827139535339566) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622761) (lf 9371756733043346669614) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 1157560355305472038) (lf 122609976533143) (lf 122609976533143)) (node (lf 138005018534075) (lf 9224137726864941989902) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270353) (lf 8855139796094808195088) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 9298140897932261146678) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 129755929124938) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 15838904340) (lf 3326221) (lf 3326221)))) (node (node (node (lf 109961364504713) (lf 3342667) (lf 97867943788586) (lf 109961364504713)) (node (lf 97318524510375) (lf 9371765728147973521432) (lf 97318524510375) (lf 97318524510375)) (node (lf 5167996941) (lf 141303619846152) (lf 5167996941) (lf 5167996941)) (node (lf 139104396091597) (lf 9224047651573859532808) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724190736521) (lf 3473791) (lf 1108015264262176842) (lf 79724190736521)) (node (lf 12416622741) (lf 7822338307344378200092) (lf 12416622741) (lf 12416622741)) (node (lf 50033618231379) (lf 945844442366623764) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513849524) (lf 93467883945996) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14698143901) (lf 918844288233209928) (lf 14698143901) (lf 14698143901)) (node (lf 16845873339) (lf 9371873826633658515502) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 134151828414506) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513899808129212) (lf 111060204470286) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100617059377319) (lf 7600833256674315042832) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105535) (lf 9298122885732774887482) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 1071972170840522834) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 7305676347593705472022) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3359067) (lf 137450362978346) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 9298122867041077215256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 945844441829752844) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1062958372837965832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182836931263069331460) (lf 878296495538143256) (lf 15973843054) (lf 10182836931263069331460)) (node (lf 135802102669491) (lf 7379481342685233922078) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544200349672429731860) (lf 1157533965952270358) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310323383) (lf 9076707888363561631756) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020239958036) (lf 1144027568137027662) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8389107765) (lf 9298059832039456702516) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905995) (lf 1157555958064201778) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099733975230) (lf 9224443971639603740686) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121824393) (lf 7896044212248988041232) (lf 97318121824393) (lf 97318121824393)) (node (lf 630857) (lf 9371900864724097204300) (lf 630857) (lf 630857)) (node (lf 761937) (lf 130857722298401) (lf 761937) (lf 761937)) (node (lf 3309863) (lf 1098989369819742230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 918828891648401546) (lf 3408241) (lf 134156257738802) (lf 918828891648401546)) (node (lf 11879702697) (lf 7895981168451274506268) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 1157516373229092878) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 9076870015751124008968) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 1080971123422527516) (lf 1126035163148402806) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 9372026940224896368670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 891803990382395425) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 5534689832924518449166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551960982613844549646) (lf 6715299469142098378768) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228341791) (lf 9372080995515052818484) (lf 4228341791) (lf 4228341791)) (node (lf 16846119123) (lf 1071965570347876385) (lf 16846119123) (lf 16846119123)) (node (lf 3252619) (lf 1098971777499217940) (lf 3252619) (lf 3252619))) (node (node (lf 837765199746654346) (lf 7379400274593406222360) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1035941177416278210) (lf 8043744303011894837332) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 2105561) (lf 1157562559697469558) (lf 2105561) (lf 2105561)) (node (lf 3227955) (lf 1108019658819026966) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 22541129293829) (lf 3211591) (lf 8781559997477323096102) (lf 22541129293829)) (node (lf 15906349229) (lf 7527055291976643887128) (lf 15906349229) (lf 15906349229)) (node (lf 181425459003467) (lf 725160912994074632) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846266603) (lf 9076437670186895654920) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764490) (lf 3342715) (lf 134156257902662) (lf 927828394321764490)) (node (lf 133053390684339) (lf 7527109337371195686940) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027448525) (lf 1107974028549603342) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 6124994649384040972300) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122774184073) (lf 963877534318641198) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 9371765740242601426990) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 1157522972178006058) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501002938) (lf 97866064740366) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1319057) (lf 6641539514444890226704) (lf 1319057) (lf 1319057)) (node (lf 516129) (lf 7822320309438543102010) (lf 516129) (lf 516129)) (node (lf 16980353229) (lf 134153975898186) (lf 16980353229) (lf 16980353229)) (node (lf 3326223) (lf 137448886583316) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597722763) (lf 3457359) (lf 1062958375119667242) (lf 9597722763)) (node (lf 131403519221927) (lf 9371846792941266337816) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 725160913262510092) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399416012) (lf 8781397851398063046664) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 114908697059465) (lf 878288798419763216) (lf 15839412306) (lf 114908697059465)) (node (lf 16443220149) (lf 9371864809538799108124) (lf 16443220149) (lf 16443220149)) (node (lf 185823505580115) (lf 1071945231933227028) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 97865930522636) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12550660235) (lf 1080973874818842696) (lf 12550660235) (lf 12550660235)) (node (lf 12819325099) (lf 9371927869829187059758) (lf 12819325099) (lf 12819325099)) (node (lf 16711885015) (lf 1125993376136511530) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634747966) (lf 115458251046926) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1035927981531660455) (lf 7527055287578597376016) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2105533) (lf 7822347338732888768584) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 1108000967859552338) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 1098971777633435670) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9887652997286160605188) (lf 3375457) (lf 1108019660161204266) (lf 9887652997286160605188)) (node (lf 8781505959783715618958) (lf 6346391615862070296604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556239) (lf 129753177751564) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 9224281838754483224584) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516339658901) (lf 918841536568459288) (lf 16376512622) (lf 99516339658901)) (node (lf 105015642841239) (lf 9371729702649489375262) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470319253) (lf 1157540563022135318) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372063017957968363702) (lf 130851279847436) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12684861589) (lf 1135023667417153620) (lf 12684861589) (lf 12684861589)) (node (lf 12685107373) (lf 8043699249423435006004) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1157560356110778418) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 6567716511551922028564) (lf 1056895) (lf 1056895))) (node (node (lf 1400875) (lf 9298059812248247402512) (lf 1400875) (lf 1400875)) (node (lf 696397) (lf 8043744299713359953998) (lf 696397) (lf 696397)) (node (lf 663585) (lf 135255768875041) (lf 663585) (lf 663585)) (node (lf 3506473) (lf 8781596017478249103382) (lf 3506473) (lf 3506473)))) (node (node (node (lf 25840603766799) (lf 3211639) (lf 1108019660698075186) (lf 25840603766799)) (node (lf 11879686289) (lf 7527055294175667142684) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 1157522970298957838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 7748272099076415275020) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1252047979033116695) (lf 878297595452440606) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655861) (lf 9371765736944066543656) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1157536166049300518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 82472901722126) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14966579351) (lf 7822104113566684741648) (lf 14966579351) (lf 14966579351)) (node (lf 8523341879) (lf 9371846809433940754486) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 134153707200582) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 97866467393556) (lf 3326211) (lf 3326211))) (node (node (lf 1053944579064422538) (lf 7895909108658213191704) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5436416071) (lf 9371927890719907987540) (lf 5436416071) (lf 5436416071)) (node (lf 9445732885817342951584) (lf 6272523563778688778248) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391797) (lf 7305676356389798494246) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 40134926082057) (lf 3342663) (lf 9076743931454231822374) (lf 40134926082057)) (node (lf 1433647) (lf 7527082313574408159256) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 801729253485199368) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 81372987424776) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3441021) (lf 115462277578826) (lf 1187857)) (node (lf 33538661834773) (lf 8855274910680699322396) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 725162013311025172) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320661) (lf 1062931984826941452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101715094446217) (lf 1144021519816441908) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 9371783754641110941742) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798001593970114710) (lf 1157536166317735978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227422780) (lf 9076599803072016171022) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1474728) (lf 7822131135164449013776) (lf 1474728) (lf 1474728)) (node (lf 466993) (lf 8043708259921224646714) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1157560357721391178) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 9224443974938138624020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171595) (lf 3293523) (lf 1062960574142955562) (lf 1171595)) (node (lf 131403384971431) (lf 9298077831044803428376) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323533) (lf 747686058225090572) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399170220) (lf 1062942979674947592) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7674638256168252850312) (lf 900827137522073616) (lf 137453047332946) (lf 7674638256168252850312)) (node (lf 31339772796967) (lf 8043735265026314502172) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361377491) (lf 1125988427461771284) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537855774774) (lf 9224173754562449391628) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 102265185861770) (lf 963882483530252364) (lf 102265185861770) (lf 102265185861770)) (node (lf 16845856947) (lf 7379517383576880857140) (lf 16845856947) (lf 16845856947)) (node (lf 14564368537) (lf 909824992068845618) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889967) (lf 130851414065166) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1384489) (lf 9371729694952907980816) (lf 1384489) (lf 1384489)) (node (lf 1450145) (lf 9298113886230101524552) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 15972810785) (lf 17114587343) (lf 17114587343)) (node (lf 3522845) (lf 8781451902290172985366) (lf 3522845) (lf 3522845)))) (node (node (node (lf 95118293049483) (lf 3514795) (lf 115460666966066) (lf 95118293049483)) (node (lf 3288719377) (lf 7600770212876601507868) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 141303619878924) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407143362735) (lf 16375676936) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 98966516727957) (lf 878288799225069596) (lf 16779214970) (lf 98966516727957)) (node (lf 135801968418967) (lf 7896026205547059920926) (lf 135801968418967) (lf 135801968418967)) (node (lf 990910679573217428) (lf 141303619960854) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372058511608756486326) (lf 1071986463082397708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832607389) (lf 1135026965952036954) (lf 14832607389) (lf 14832607389)) (node (lf 12685058205) (lf 7896161325630509187124) (lf 12685058205) (lf 12685058205)) (node (lf 16846135515) (lf 1157536168196784198) (lf 16846135515) (lf 16846135515)) (node (lf 2105599) (lf 6272640663966070390804) (lf 2105599) (lf 2105599))) (node (node (lf 163830319906859) (lf 9298113855443775946768) (lf 163830319906859) (lf 163830319906859)) (node (lf 1630279) (lf 9371909873022863589454) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 141304023318650) (lf 1827025) (lf 1827025)) (node (lf 3260715) (lf 16375791638) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1216014783430656015) (lf 3309943) (lf 8781560015069509140550) (lf 1216014783430656015)) (node (lf 16174686353) (lf 9371729701549977747484) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 1157536164438687758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837104) (lf 9224011624975863758860) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 118209782210711) (lf 927848736225869854) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 7600842279266732589100) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 11141390374) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702429936701104186) (lf 91268994875406) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 105014031999119) (lf 6198808649475800924176) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325103) (lf 8855364996966898057270) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 1126008766681628705) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 108861583835156) (lf 3482023) (lf 3482023))) (node (node (lf 1351112876781576204) (lf 6641539518842936737816) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5973286921) (lf 9371927891819419615318) (lf 5973286921) (lf 5973286921)) (node (lf 1990891) (lf 1062926487000285192) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 9076563787469136674854) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p31770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226a1a8c7650ec2099431b86390ebe1d8c5c98b91172a1d542f483c3076e0d4457b830304d21ed406187e70dce220c442877b0efa226c43886750b9e125439089c906a6019c31647e78f6a030c3af8763172617cc2f783c3077a149c297853117162ddc51781250a16100a3f2c5f307860f043f347b58eaa1d843af8b950ec62e4c256835115ee0c0c3f287b48fcf019c06047e58a5615fc37384cf1086220a3dac75f170a32cc26b8dc686a31d943b082650c721d8c6e3868b06a119c63c187b48c5b058c549435183321aaa132c62d0c32186c3af876517221d845ca875500960864580826506a207fc3f287e70ef61dfc43788a10e42173c338910d170118b65b9862d0c3217fc3af87630eca2e443b08b950eaa17cc2f483c3076e058c549858706a61c8444d877b10de249c35491d50c7e2dec0cc848d15ee09a433a4b738bfe1d8c3b086ab185e249a316c75f0ec62e4c3b08b950eaa030c5b98b4703420d3c17f862d05422dec3fc85830efa227c3904b738c2e186c3af83b7075e0aa41a18b731af3351c69483211b9930be61786170c361d7c1db83af04320684154834316e6354e6f68d310642354a617c04b0ebe1d945c88761172a1d542f785e904322c04132835103fe1f9c272877f170a2284335c57f0e4119a633585f90cd12e063af8765172217cc2f083c1075e190412a847d162e191c5c049278ebe249c2f985e1185e00146bc803f008e325423c8d9b08aa2e02685c041000930be3af8927000a317c685803f0c2230bc0e681baa42f01140024d0b9a161d7c1e083af008a00fc6988c95049e089458b4c2f992a1d7c2f983c3078230bc05f80a11391485634b833f0531484e6c184531bcd44863469120a4230c8489f520f807e051a906c7650ec2185431b520b897220f6000883d10d21dc2904c6070cc5481e19f813ea2ab18241f9488d8002008c3b38785911a1e123e8c7d122aa0f92902c2c30f91480e28583f2a40300fc00251ff8aa212da8fec7650ec2186c31b51fb8ebe16fc2fb51f98eb6149c2cf85d887e70f1c1f951f7a372054a8e5c5e10ebe472a8fac8cd026304c400251f3862a47c6188819ea3df1a4c14c51eb8bb247ac39c51ed8bb245d48f5d1b310ad47a60998004a3cf0f2c28b51e584de06bc0ea48a7914e22a444c51e383260d641be83c4a2730e140d791c92271478603d807913f9477e3448604a3bb09b410e51db807200128ecc81707c946be3b291aea3af17842f183c4a3ab164422246858eca1a128e9c41b08f1474650180771431473e40283a495c7000c023847908fa18241f84acf95c601ec03c8ace95c72b8c03b8b20a39b0f1c00251cb88f211fc30f86648db31b642fd86dca3930bc48e3c693052d471636a91c38c0600128e0c03900d546fe8d987b6a37b0c8414448618f06218289cc1af05d11e8e89c87a2a3771df444251b98bb21ee444e8858a36f22743f24843913a210a42ec78110ba17628dac5dd08f1200e17b86bb074a45d440191b39152229a3fbc89d0fed46c62a086f0a35f129434251ad8c2e18f28d5c33505aa46a634b8298a34f185c31d51a5832a049c2f783c4a347221c3fc51a18d1e18128cfc6250c094676308860482470654091519b8c2e1812651c60b04921d143364ca19942328c1e24d179a2e34541e251998e8a1992674cce719d20f128cbc2af232b072c0cf519181be46440725193862a46423efc8690fbd464629f8126a31f0aa406f4ca7994a329c1e2511b882a446c0f04127832a049a3c8c791111e209a8c6c5fd0009462e414883aa31345fc40c5187a1f2209a8c2c6090c09460e3138604a30318848bd517f90f61e4a8bec3c90c4e10aa39ec7570b521cf28bdc6070c091dae40b876b104e10528bcc73f0c0e1b7a8bbc61d0c091dbe3c9876f0f9606a21f5c3c707d545d63ab873ca2e71d7433983a510e621d4404489190f622428b8c03b040e01aa8b7c6930c0945b600183f2909322a4424516ba236105a8b4c1df224b44943ed5167857206823d3c8690f4d2fb63b287610ebe2fb43228be8a2cb089c1158c72a26f1a4489b481d90aa20728b1c41922c3446c0f1515f844a078a3bcc7790fc545763f0877580021dce3ba8772a227444c1f1515b8ef21f428acc7d122af0f9c8aac779103d454e44787908f931f240d651518a1604228a7c4b9229b0f9c8a5c817111e20e2414c87b105145261628288a2871d943b091428f3b22343ce4b7f8c9219145bf5147850e44f425b483f90aa20fa8a2c8691079450e1048638a283089c0ef513f89720a2489ec83f10aa1fca89dc22b035944e644787eca26f1d8c3af83bd075e1b5436b850d05d11f263e4876b0fda0a2289ac2c319c51e264468788a2671d8c3b084d70d5144c643487f0a25f105c896c001105244ae43d876ca25302bc893c0370131449687c81a8a2471aec59e51218ec61d8415586aaa23f20b420c511d8796181288dc7e1105b2154416511988a6445e20c911587ce444e88388269023223440851118ec61d7c28486d4a21f1d943af8b35166e190c20c510d8c02442e01b8004a2131f840f15107911e205a3eec87b0fb944165f2864517c1440e36a82df0a2d440630085ff21ff142c26450fd835a43ee3ed90f9911e1f2287bc45307cd43d669482271b8543ce6d8822719f543c624882690ce5) (ReplayFast.packedGroup 6 0x301c29883052435053e0c582fe8153028c07487610ebe1d9460483530b0e062c3b18c070bde0f0c1de812501b6030c5b6814f0f761df43fc80a886eb1d7c3b18765180e1d8460480a301d20d4c2c3818b0eaa17bc1e183bd06ea294409280c317250e4e3de878111461c821bac52b03160c1406482ff822a1f640a74267808e376a0b8c049000905a6685821c81471d843af876518120d4c051877b1136161c3aa872081530bfc15040a78bde17a42e940a58316053a051c75f0eca062c6cd8763180e17cc2f783c307821eb40518a510a620c1408980130182278400e840d178d028e3af876501462db44418763180e1d842f783c3077a0ebc052812501b6337c5fc82ad0a56029c17d826505da1a1c35440a787860ef42f7812519be0ebc3af87630eca301c3aa86e30d660bb413283f90d1644ca052c8831b361d7c3b18765180e1d542f983c3078205a46008527014a2784060802515f20c0c62a91fd0dc902963af87630eca301c0b48c010a4e21643e187611812161c0c58d9b0eaa029c1c9830305f62be4132826701f2045c57785ab0bb205c405480a51825029e3af876501462db40b48c01100a062c3b0875f0eca30241a98755014e0e9442c875f0eca258c002875f0ec61d9460385270ec230242c3818b1b361d541ba8aef0b5648642ec43758eca1d7c07c826506d604dc5d9426787860ef42f781290ebe1d8c3b28c070a4e21643b08c090b0e062c4b1875500562f1c24985d923f216ac6028aef04c704e400241698ebe1d94402876118120d4c0c58763180e1d5407d80fd15de099417d8375074a1d7c3b280a316da1f0c0c58d9b0be60f0c1e080a713c202f403a8168814f1d943af826704c62be40cc8b0a814720143e187ad0ec21d7c3b28c0906a6062c6cd8763180e1d542f983c307820bfc89a8a51243a171c293852f18022f1c1ca80fb01fa2bbc1328375074a05c403a80bd13c2028c05343959b361d943af89630bde0f0c1de812519be2e6c0f340a38eca1d7c2f783bd072a099c0518af902e200ac57780fb024d029e3af87650ec6301c90e852f178e149c60085c70f5a44d452882ff100a1f0c3b08c0906a6062c6cd8755187a03ec07e8aef04ca0dd41d2817104ce029c57c802b182548763af87650ec6301c17f888324371d543735219891e2e443f351fd90b21f0c3b0875f0eca30242c3818b1b361d8c60387550be60f0c1e086b904ca03e457785ab0bb205ac03a80a5017a27828dcc18b05421fe43be87bb029d44d617f818b0a62031c088510d8ec61d7c30782dd0d261b5a3d8c1c30f6243d643a87d4971706345c543f98ebe1d8c3b28c070bde1784671851907f1201e1d28113100e1ebe44387ae9bb71d7c3b28963000936b60aa80e09b371d943af896323b535e68dc8150972317cc2f48b909adb217c3d94d4ba1ea3402681c043000930be3b2875f0c16092c3324c299ad2362c2298dc282a70d4c0a94bc3815e11e25cdc5f30bd212442224b958bb21ebc443885a97271c8445187810f7a053a5c8c04708891f0645487c0971704543ec815297031afc3f68877911e21da5bdc1cd033d2dde25a913d05092c063b1875f0c1a1b5a57bc7630ebe0ef41d782e905d61a1c30685130da921ce0d587cd22620a120f3c1e70ec61d8457b82b92242067c35581cd0d0e21ca0f3c1e715262bdc2f785f3080a1d8c3b082b90d621aac26b86870bc217bc28a875f178635b46d684ef1bb521ce6a58ddb077a0ebc43941e78be617bc2068af71602079c5b9c2b9033d079e1e083af076e0ef48d283c703aa0ae40d08611000a0fc407e81bd03ce476c10e4b01878e0f041db82b90342001406f805f008a087257bc2b90fc92bc63b0875f0be617bc2068bc9003a30a21fcc6b91801059e3b0875f0bc20ebc1e1818515e21d8c60587550be617bc2018c891ad2336c5e4816707f2176437391bb10b52a4e61483fb1ad127261a1813e924f355c89a8d0e91431d8c3b085ef0bd21aac358868b09bd22161a0871490e7340c437c2eb10430b1413247e78fce36f2408c5270dcd1f9e3af87650ec20edc1d78dc70c6e47f430b9121068635e45cd47e58eca1d8c3b086ab0bfe18da3ecc7b9113a1eb23bfc77f10e51ed643a88208c5b086431c45d3818613922e6c7830fb112460238004873f0184002426584ca36f21a8c81110290996132875f0ec62e4c3b28b910ec22e543aa85ef0bd2178431c863706a20e7c2e685d30a4e14ac2988b8b170a28bc26e84df01b2036c54986ab06a61a1c39085191136045c3bd87e510de27241358674873f1ed4061875f0ec62e4c3b28b910ec22e543aa85f307860f043f38a930316161c1a9862d0e420e7c18183051136228c57b8a2f0ef61e0443787bd0cea054c248849500962ddc4e4802b01811f9e3da80c30eca1d8413286370c721d7c3b18b9317221d543f386e711062214445877b0efa1e0444d88710f662284517818d022a004c3f289c904d6125433a48a18ec21d7c5ca875501b2035c5c28b470afe210e1a787208fcf0c1417f8a2f01ae2d1a3dac7650ec2099431b86390ebe17a41e183b70f6a2a4c03481628f6b1d7c3b18b930eca2e443b08b950eaa17bc1e183bd0b0e0d4c390862d11360e7c18183050ef62bdc517886f025219d4015849116ed18b61a985870dce1c8444185cf913a)) (q (ReplayFast.packedGroup 6 0x2c2c6be4aff96122bfa586c76516192c4e5f58b2b0c8a2f9a3dec7650ebe1ef45934b0d8f922dfc1324b0b9ac613cc6674b0989de13d466b4ad389e22bc2493cad3198a249c1638cec95ff36e42788ce295f70ebc1de82eb192231bc64c8c7710431cd44104af982e6042257bc173028d1f8e3f187011002225a578c3e715df000440b888f0ed12b5644791d895a7249c16282c919952b2616287c890df34d41e083af077a0edc674886f1a2d2b1e6cf8d5f0ebe17bc2f089e319a6147427a8b32958b2c7437c8b3a95771d843af8b2f165a2a8637c86f722c529ce39a864c94a313d41638b7c8d731d8c3af86b88f7b2f7c3228bd88d731ef435c86b70d6a2c4a35cc75f0ec61ef413286b91665278e0b9809c90c7223c43149e1a2b206b24dec2c51a8526ee5fe86f917fd26de27383e693631bf437d814a84cf099c8c6488b90222f9437c8be290231d843af8b9f174a1bdc5d1426784ce17e43b28761008e204431c8d909023011402383c10be600e42fc87650ec217a44d847e58ebe052c59b86fb163d0f0e32189bd00f22b52133c9bb00ea011469485f90eca1d843af83c1075e103c4f087e504aa204413389b70c72278c6e9822911162cbc59686f71651099e4dd807507820f0c2f98039017a20441d78045081e1f9412a89e11a5217e43b28761026604f44db863904ce278c5288dd3111629cc1148b1894e7076437c8b2c94a31d945848aff0c8a374a4f1c40f0bf21d943b08639137601d402287e508ae374a4f0c045081e00fc2f985e10fca11f24ddc03f1375274e15e81ac937726ec0238c7e937700fc4db85f90eca1d8431c8c8c936f00e4022840f0bf21d943b085f30bd20f044d8c3b7043a111431b49a9a2d607824b1c6490c8e028a450c9b713b201f44ce489b9136268c03e89ba913701e403d8ad2911717e43b287610c72377a408c5fb0bf21d843af8715027a1c4a3f2c5f90be617843f2860908f120165908bbd0c8a2ee23fccacf13a51e4e040800122561e4a3f2c7650ebe0f041d786690cc6182c12741638be217941af81628fab09dc05e47d18c961054416886a8f8f16d43a947c38b7614523decb1522462cc2204d0fb03b9047e08f80e2880f101c2f684088f770d9c39747b9892e474a3d9c49f0b1617da339c75d0ce51eb625380bc8d4f1a9c2c9872c8f37064c0b145a584ee08721b7c3530e3d0bfe2bc87590b4a06241a586fb06de0bfc38f478381fa0c2c297477d8c2a19b23bdc3b90752184430482568cd71d6433546e38d160f2c26b84c68a5f14e409244958d1e1c52224cdc3044e3402133c5f30bd20f041db821d0892099a1fbc7d103550e4e11e81f684d31834134430380760012135c61b2285052e0a58dc684d31a4488841e790be1e6a0a5c3b703ce17a41e1814b02c600e41c9416799b613c46d4414b8ebe1d840f38965078617cc2f783c1077a052c094840d14a62f245788a9313c6029c88580be82971d843af896523b61d843af8763181609a4298830500262b240c587550dce222c42f87b3022603a40f38cb312ca17cc2f780a718aa100c6b4814b17920fdc900816684d3004c3b0875f1592062c0f387631816028c3aa83c30be617bc1de8a53024a09a420180270056029c4f18afb009609ac24a8303015a1b8c3cd850b10be300c445881084d31d7c3b080130ef62b243b18c0b01461d545e4852f0efa2bec13483030dce222443a87d5038d1e0601e80048efb1d7c3b08a5316de2594012800513c61d843af803918aa06640278b0c8dc71d843af85ef0bd2137c3718bfa8ef7079c14d88a08dc732cc2668da883cf459c37181e70ec21d7c4b28b9a87271d843af83928dc71d7c3b081e700c20e4e4b2800482a7161c1c981528ba7142c08145c78b0e0d4c5c9452b90be1ef2293c6870c09029e05391cc891b0bc41fcc17304ad0e5630c844c86eb0f1c34590fe85ff22940b782fb8f061f1a133c7650ec21f9c31f8266814f028c3b287630ec21d7c2f985e90bc20f0c1e083b7075e011c01f8045017a029c0b18b910fce123413387e50c7e066431b920d224217e42ff861708fa09541a181b915ee099436b82ff031e09ac17d80511882311c1628c6285f7028c3b187610ebe2b1c5648aa1157629fc17d834b06d6191c8b942ff8ebe26a44df81a51a01099e3af83c1076e316410e8267132201544d8426780a2014c53941699a02372c1628d46814f17cc2f4844503cd028e1db8d9b0bd20f0c3af876501462b140b18169014e079a0b4c75f0eca028c56287611812258c002813102662ecc6ea8c050df637b430b8718814f258c5cd40a39b361d7c3b285f307860f041de83b7075e028c07480a7018246944f08a5102d21f9c0288c13021a30e40f38c5e82d317cc6cd8267015317a422240a784ce366c2f985e9014e11143f340a783161d843af87651812161c1a982ff02a2366c4b185f307860f041db805100aa278458580bd02d21d7c3b2818b0ec230242c3835300260dd45fc82ff02a20154585842d015229443b18c070a620c140a780c716da029c05180e90eaa0ef41d786370e4244840cc85f911361dec44186e30d660bb413281bb058e0b2467640a78ec21d7c3b28c090b0e0d4c009837517f202a45288763180e14c418280a7029d0bfe3dc877b11061d7c3b2801306ea2fe40548a510ec6) (ReplayFast.packedGroup 6 0x1d7c3a7472f8ec21cba396c7610e591cae3b0872a929300ec5634783832a1e0a3e9c8870fa5218614487df03c120361d285d910c220323f8c28903c61f7e3ef87f0911705cc04b48178c1211cc1f947e9806e02bc03747bd82e6483a24ac03f13c5123620c918b097112062778afe88f708ac1148ff684b312042ef847a84a7094c1d582588727244c4a78645129507b6345860483d722a43f441679ad207b45dc82670ec61d7c3de81670d221b5c36a82bd09ce07ac312862707262bdc24689bd07ce205c44787ed104e37346a38d8b083226c4144448d8796342a1c9d10d1a0107ae13387bd02ce1a4488e41e580820e4a0b3c7bd03da099c3b187610ebe17bc2f0888b02ce189434784950e261b5c36a831b0a920af4273851705ce33b489f8cfa82cf1ef40f68bb904ce1d8c3af85ef0bc2059c2ff86270dae1b54273851705ce341c6898cfb129233dc4de8afe82cf1ef45dc82670ec61d7c2f985ef0bc22bac23f848d15ee059c273851705ce1b5c0de86031b9a36a46448459229e15242a888111b1607ac215416795ee12342f085f317722bac23f87bd0ec61d7c36c82e71b9a059c644845903ca253257fc551229d2bae3de888b04ce0104575848d047a1b740fb82bd05ce0c6c57f844f1a8e059c58f828895ff0f24215813b01392bae02087bd04ce1d8c3af85ef0bc2252436e82e70a2e47124a4c5e90bc215cc2f98bb908ee01040f68d071a2633ec67b855108a62524002488b84ce1d8c3af85ef0bc22baa3dec88b0ec21d7c6e68625008a0d048e1871483cb1d943b087bd03ca18e46de4adf87961a54302488b910a222a563c61b041a07d24decb7d08a631fa4a6c7610ebe2f745ce86f917bd222e5d98af70bde178428a86f503da2ee42f985e908ee15cc44589bd008a2b1c277894d1b0d2b1e2f485e10dea15cc6cf894d88a6253400249bd8be62ee42f0847716662df44b1845318fe367c022823d0e6a2b1a445c5e90bc21bd42b985ef0a2a2e4c67b845316651dc63b880008dbb08f40de448d9a0207b60f6862717ad0fe608086cb020507b60d1848d04ce26f489b86dd17721d8c3af85f30bc211dc0f683f90bfe189436b86d51b4a360c6f382bd09ce03fc90989e1043e08ac4108c9c87f32ee42f0848d04ce068c4de91370dba17a444584950ae60f041d78045028e0fe40fb44958ec21d7c24a488b973e07b66b485f31772178423b81a3091a099c4de91370dba1d8c3af8af711160c6c0228adf03da17fc4f186d70daa0af42738aff16fa08ac5d74aff98fe320c63b8551227d2b7e4de848d04ce068c89b85e90bc21bd42b985f3177211dc614894d0c0a1a1c6e3488b8bd2178437a85730be62ee423b881116fa114c56f8c7e902320444d8888a929b1d843af8949129a1bdc4a74afb841a111257bcbb91b852b7e0208af6924f028c3b28761124d26f63b1848d04ce1d7c34986d705be1b542f785e1110a145a445c7610ebe222a493cba10df22fa2246c48d110b0114432c3cb00092086020809c891b123435cc601242d12365dc81a30ec21d7c90b8603091a1ae4432888510411ae60d1848d00061ae40fb486583460ebc1de82eb0bde178428a83c1043e095c57c8864891b180c00183c9177217a42f083c1077a0ebc56f85730676051c0fb848d053121960d18927075e0ef417585ef0bc2145457f8765170e09945c68bc68d73068c5dc83410bde178428a8821162a01141d783bd05d60c6c43289bd22fa04ec585896308b21ae457d8d5715f2249c5864b0b834620842f785e10a2a2c544de83af077a0bac585810915fd26f60d183af077a0bac2f785e10a2a099c3b285f3089e472c57c892715fe2f1c1328645170d21960d185ef0bc214544108b15075e0ef417585f308ee21946ac8def058a2c32432c5e90bc215cc0d18b15075e0ef41758b2710ca1ae41328963137a2c2a5edc0a100fd2f6688387ec97af450c6de46dd84ce1d8c3af85ef0bc20ef41d782e90a2e1b724dec4ef13792f1e4938aff13c12ee62f9875f04ce1d9431086630bc219941228479176701245d8c3c900092ebe13387630ebe1b5c36a82bd09ce27825d6c3c904ce18125d2c6990c091e5e40087968f2b21543ca4b8989ea0f9a575c69322061b5a56fc7610ebe1a5c5c449dd95be01e44e3487595d601dc4ee484d9b3e37bc55d8d348edb1db40004837906e21d44264ba38ada10aa43ec86910f9224e4348892973f0d046e649bf937e01e456b4b0b8ec61d843af8bdf17b62f743de8de31a9e36c46f386b716152e4e5c98d0e973735a46e584ef1b512e363218dc296fb2e345be8d72972733cc2778cfa97230f9c5c7d1070fb52e3622b84591abd2e2619e871496ff11544f04b7d88aa3652432c7351a0e353c6d88d95058a219257dcafb1939219613287630ec215445c78b8d0df21ad489f464b87ce192c432881896db1d943af880496671d843af8bdd17be1bdc5eb49bb8ec21d7c4dd89b117621bdc5d7486590f62192593c7650ebe378c6cf8db908a615445934b31a25a1062593d105165126ee3b0875f13762eb2590c33b03ed2c7e8ab87f4963b06b43b9c0010ee61f3a58ac3af077a0bac3b08de71a0e378c6a78db1058a13bc1328b890df22c2e37b913e90430ebc1de82eb1ae6360c6be8cf3104234f2584c73510f621943264aff95fe))) (q (q (ReplayFast.packedGroup 6 0xef41db83af22ca2cb46744c559a6208a464a4be19a721cd469a4b3d967a2db602391cd02d12cf63b087650bfe18dc2f985e90c5a111220ec41d00092ce61358d28815318dc2f980a8965b08a41138c6e96472e3c0ef4b1985160682457c77f115d2aee0e681b8929b25343b286450dee249c2248be095271d84596875f165e1be437b8b191652112609e80048727258c3b287630ebe2ce43218b3c82d335a40b485f32266178423b8b251b16099c3b2875f08a60e4c2248dcd1b8e216630b91de889317bc2f98403226617840b48477164a2c8c4218a9308a62aec22481cd10b12c968998dc290b3099c0dc885882d3315430c83c92266099c3b287610c7207e43028b25108606e442c8d0103be1f6c6e390f922421a1c0b481ac964b07e42f785f3080644dc5498dc316471d943af8b6d12c62c8c3218b24a26f07340df81671a5234042249168a26b0c844304c5582ce18643b087650c6e10f462a800f1ad244dc2279135039a2a4c88151359a5244cc89a513782ce1864899913704ce06e46949135889244d289bc7650ec218da89acd29087a315400786190eca1d8431c81f91abd44ce13387650ebe1854332512b8c2a198a891c30d0de1447634b82a9052d44561b1821ca223094c12a826f0375443629d853307d5441634a856f098d440e57783e28dc3027404b827101811af637086bca1ff027c02c4b33843e2cca87ec03f239943de20685df0a3143c622984149bdf332c40c4ded860e0bb26f3c19d033e07e414d82f29bc716fc23b4cdb99b633641e24ddf82f2091c04e4ddb89e62ffa6eac05b0f1e20ba6e9c68919d9208e29c81288fff45740f043238646154c41187fe9b730a6c5bd4da989ce36962b78c909b3f187456f4d9b858e0a22604c1f918112bfe57f81e09b2b09d410e4d918796476a6c3c3cb2401360e01f80989afb0d7413683c49ae718241f74d638c3a09248cc4d5fa2ba077a6acc1bf0fbd355e16282849a9712843424d478a2a040a5f2c697054e2f923efc19f033a0a6c0fc82850fbe077a69ec53f0249344e14d819e9a1f0aac0cf4d0789de0f9267dc49b07dd33ce18781d499db0aac14a4ce38562067a38cc719105d337e10f81e299af44c43b84cd38e361c541c487c6999f0d843984ccb8fba0782179c1e10fbe0a1a177c2f307520bba662c549085a105a659c54909ce324264ec4a50a76100a2b1c5590ac617da648c69509913236058806a963f2c7c25c4c8980121dc23b5c4530ed643da340c49b0d01320e20c918b096d31fe0a0819302ba17da5cfc7dd173d1e563ca87e098ef20f425a47198ef2077a38bc7190bfe1c5a631c22903bd1f163e283a498bf152420c4c598a921ef2623c2c50359310611281ac987b43f40ef4c3986361ef2609c31b057a0a62605c22503bd30260df819c980f07340cd4c05843e1f840ef4c0388aa445420a4c0196f6073415b81b903760e141e24bff821a002407a87a70ee12fe63ba87f305092fb63bb8beb905e10525f4c0090eed2f9e0b9809497cb0cac14b4be386120bb25e3c32f178d2f7e158919497bb0a1406584b497af128c05f4bc786720f125dcc54501c52ebe15a81a0974720ac898889d05092e862cd83670f352e7e18d81e09107220c2e7871e973b182c11b8b93839206e25c6c38703092e1e004877496fb126c13e868496670af40de4b278832139c22783f2963f462c20b4b15849606e2586c0a1000e1db43c58058961706fc10f81b895ff07e40d04af78c3a0f1c30491de95d70d5c10e4ae385562b5634b833f052d2b1e0f08287115307e444ec29b0341223e56a8768910f00e40aa81448f470a143d180f490f70f1c8ed486988aa0f9a42fc6bf09721ccc2a4871c90070ddc401485b831647da1e1c6490785054e0c5815290b3059c6a54857861244e22e3c18b0b8d215601f8ae290a747848e8484382ce34a2407c04717450dbe3ac836e8ebb1d6c42146e78eb61b9a372c75b0dc905460c58150829b062c0a647398eae1ce239dc7570e751cde3ab87368157063c05540ad831e02b233ac75d0ce904560c68114822306340884113831a044a390c7590e411c7e3ac871e8f7f203c3df482390be214a400c85f10451f1642f87c48eef20043bb47f590021fd23d5c8010f551e3e400878e8f5321543d447a190aa1e823c6c8550f19212e443884a908b221c42247fb910e1fea428c89d10a120c644e8830909f22a4427479f90d21e7a3c5c87b0f151e1e44787868bb3216c2ec480b90b21762404c8570bb10e9640583a48ecf20241d240018ece00023bbc77700011da63b4800093c71d94133875f0cc505ae0c4816a82db06240b6416f831205ba3dcc5b30f711f1e3af87c68d4f1d8435349bd8ec646c23ddc7610f751f560cb87d48f5b065c3d6452f832a14ba335c34f0cd526c624f91d4929b258c5f640c1832e030205fc197017d02f60cb80bc884f0f24213418583220612341c7650d051a063b286808cff1d9433f467d8eca19f2262c3cb0989130e1e584c289830f2c260494b8eba43c21f8c3c707e10fb61e383ec87df0f1c1f744c78796131a264c3cb0991108e1e4842288570f242154129832a04a2092c195024910961e4842488530f2421447318ec21cc2379c7630de51d4e3af87528de31d8c37846ef8ec61bba376c7630dd91d463af87508e9f) (ReplayFast.packedGroup 6 0x1e4620c87910101348e2e085c30cd9347e13a83570789345e18483c49a27306467bc197032a33da2f9c191032a17ca680c19103260cec09f4cf7839a00b264cc197032231ca63fc193032a463a639c23d01292b163068ac498df13748b384de98d706440c9813e98ab13c48a74a43832606540704a07832e06440ca8a4312f201e45034c2f8d321312614c6390c760d842cb872c9803126c32b82730d052f8630883ee978f17e431e8639178b128434147ab8f56207a5dec533177716e42fb4b7d8cca19b45be81b8975b15ac2144b9b8d2e0a5a149c2ab05252db61618b3d8ee606aa59dc5370de12ce6286869109892cde18b86f2966b031c2948110965b03e4092414d80a20532592c5bb07121b443a74b1386ca18d43974b0f8a8a0c6409449ad961e014402a89ac961f29ac0298984960309fc0604ad78a6a150c0824ac58a260fca550c5450de52a4e347917a943700ec0f9837f03e9278e2c58591098d26fe038806d04ee02fa093c0e501c20c4409349bb85a606ea014c0291af9258e0148c00929b00a463f45638052158a493c029178d1ece01487b2911700a48f145f7805217da1e2c029078921e62a4844f0855077660481dc909b16bc1bd91ea81e732243d380f29087298c07589f6902315bc0a047e780f201dc1c947e5815e00ba3f1c625068207d23b2c4f505920fda014c0291b791d8e01f888a8ec31894680475f8a260baa3aac045028d1c6619087f08c5b142c26445f385b604022f7c03b00dd17a601c815500e117860aa80e487d3011c2b6842887831154133d1130829059e103819c829701446bc40a9839a00ca014c14b1b162ce4133861502ce02a42278029043e1d943b0920d0bd218e2135d1610829099e0148167015217cc0a585e108fa02448e640a981520fd413383ee82cf09ac31683e9029630a40b343af839a06720b3c029043e1d943b088430bde09ac01483c1075e059c31683e904aa1804900462d829617cc2f0847708f21854617426b82ce00a410f87650ec20f041d782510c2a0fa49068639089e10b40fc8393108509960fc81de815309ac01483c1075e02a412a803f239a0992054c61501510996132814b089e0fa4614426584d634a40a58d8b0052087c3b2876104ca17be31c86370bd307e4216839284cb17bc2f9840304d634a40a58d8b0052087c3b0875f0bc2185430b84771b9a2ef45508bba8153099405443e984ce1d943af912a877b06fc68943b78c2a18121c9c719082909963b287610c5902a60a587650ec202a20b4c7e303c5052e0a58dc702d20994134c3c92401099630c89e300520f041d7826b04a905a6135802907820ebc0b4846708d209520b4c6190ec21d9431b841b0dea0edc1d781690d1a0d0c343868b0bde178428a8b9b1375052e30c83c91b8e052c6e641698c322eb20a5c26723bd00a65b68028827708ac0d44029967a05a41e382670052029e30d86048147186c106803b03e500a60148169078e2cf413386050c2e3732014cb25005205a41e391330be61784051847d014e258c4a640a782d200a42f991330bc2028c23e80a702961cd437a87650ec217a4132864316761bdc59a8573027609a41e18c9884cb05a42f991330bc2028c23e83c71525029e39a86f50bd2178405382650c86204442682690ae509963b287611589029e4b18645124d028e87e81688053029c59e816922660fa40518d8704d20ebc18d82670be6178423e9203030a00a414581bd04ca052c1c98c6f19320b24635414b878e17cc1e091db017900a62f083af030a099c2f983c1077a0a5415e82f103720fbc1f984e702960e4c01480be87271d7c1c989bf165d0e4e3af896310e9052e3b1876118e6326435f88790fba078c3558c5481471bd41f480a70fce0a2c2f485e10ae605a41e3920102d244cc133875f0be617bc2f485e108fa0fcc051851905ba1f92051c3930296028c3af875505b603f407f8b2d14362b5c59b8b0f165e063429885ad0af21d74243886f8b9e202a3f3c5e90dea17842b98169078e44cc133875f0be606f4900847d0fcb2cb459b8b2f10f611143f384111b150fa60538b3d0532029c0b483c72266099c2f985ef0bc20fa43f282db10de14641f9920108f921be05387e5167a0a5c13381b91b221d943b085f30bd211140cc863e8fcb0fa41de83af05e205a489982670be617843f292031b0e11f23f2c6f50bd217842b987e50f7a2cb21f4c86f014e44cc37a8b3d02d2099c3b1875f0bd2178413486d505ba15cc27387e512c6089c879881119ee15441f48b1f079e2f12437c0a7224234c2053c6f502d244cc13383bd075e029c5808be110de34e40de4b01875e0edc1de83c1014e345c68f86f5167a05a413387630ec21d7c1348b010daa348c15e84e70aa244fc25c88410fea0a1414d8d34814f029c5898dca9a87447c3f04b138dea05a42f485e104d215cc5898d8a9a730bb437a83b7075e0d0c13385f30bde17a42f081b9039a10341f783f108fa03fc2858573241d029e39a8dc7014e05a269ac6ab1aa52c4e59e81691602099c3af87630daa139c15e826922661d943b08b131b62350c19087f110c20a244b181f90fe618fc416842d08292c4e2a892111a9e12e441d88290832258c887439387261d943b1875f1625029e43d80a69a0301141a081f6992b0f1c2484b2d8782)) (q (ReplayFast.packedGroup 6 0x1322230c4610cee33ea979c1950326037a978c271017d4bbe2c484e4a5db056c1e252eb88f216cc2dc92d68437086c10983c4a5d30fec70752e7847e06e2972c46708561ecc21352e385b60a52970c2dd052947668ec86daa5bf137429f80de977b16242c8842889fb13f42624bad87ce21e425c456b8ad62eb45de842aa5bb20bc20b44e38a260fc2270c4e30bca138296dc31b043e07da21dc43b0bed4b66101823303e54a9641e84b69063063c41848038eae200a182c18d060948ee1be923a909b0624426494d807225328f5c1cd23d533ee3048cfaa3e333dc8f8517386fe45ca0a9c35302a5098613092a483d30d5c0f4451f8612147a549c61d152505362c2814c966b0bf459a45c78eb2171a0f8c61b03e14ac635192b0a55b0c5c95652d78d321322904c61d24112cb61858b2c975b188c5d64c9980823262639c04118e545e6347917885271a341494d69847e35a296ac33b0ea9358e3058d6296430114590480f8796203a1b7c58706dd01a61b180688d4b14f4352525580864952969c61107e549c61c79270a44b0e3c91252d18c220fc2680c0451a014b3e2a08b3695430c645504b0189522c023f1c0450fc52c4e2cb8b12a59b1a6414c52cb8d320a5a3ddc59b0f75460e1e49182a593152427384c895ff1a34155829306362bfa963c20903414b1618a8124a587127405e52c186ca4afe2c9872ea33b0f1c8ce52bd856e066a95dc4590456278295cc4f507c94ade30782e703794ad634982df05294ace34686aca5630d84189872d0bca1bca957c26d049d4ab629e86f2a5570d6c383872ca553063417e91cea54f08640ce52a58c8e19ca951cf271e7e114c7974b9584de0e140d7824e83d31c440f48342900f2e5408943058a620c1440352a18d1e466a94fc65708f94a7634392989063123c028880b106210ca0f8c20903e12ca6307860495d306440c9814293b7065c0c88ae913b601dc594529b8c0e149a94cc607076d4a5e348850909914a561df83ad049e182c12a52938c56181235fc7350d7d10f630c803d087a10a254bc04f152d4a468a584b4a51f115c11483929107220c373484b8bb213de42584f69b871cfc36b8dc322f14a3618382f0a517488c2fb432986520a5a944c327052d478e93f91e2a50f17f49004a5b8316063c0c4897d004e296a942c5b10a2d4a0e11e81b8a21f189c887406980d245c2352c3130d4a1bca940c2770181455629f84dc8f6745543d98d728f23115c1158790a4ff0fc424c83f2a4fb1f5424e84a90cd149ee2148497085549e630b86890e461c6a93bc2a7052d49d6328849b0d0507b61e581eca4e7115c5984d17867601141548291052e17fc59081f5033e09b41c282051a2d49c62e1874ea4df0aac34686aea4db0f24407856d0bfe1322935c24104620f1269ac297060e0a62648c37d034234d40cf4bbd892e1a544f1869519222ef42635269899a12da933c61f085549961a0813ea4c70864930c5f50bd6110c3e0475f877606441d6819502021d7c08152098e7e4822573c191032a280c0778ae6a4bf13bc2788ce0a4bb06440ca82e70201496e27882c3227d49660cb8191012d495e2b68d60a4ab065c0c88469012d494e1fa802ea4a3065c0c9806a8f83065c0c9806c8ba706440ca85d28f6f02940b687c10f6d493e0dd924d8be2178c30786110a39492e66b8288a493065c0ca81bf003600d46085247889e025a922c69706561c52921c30b0375023624e808ca4830c3c18381baa47f17fc1ae83610c7948f610c81a0a4770f1419482eca47300fc0b987bd246f04fc91ac58f0f3548ce0168033094e1f52918c9a101d625e2917ccf505923342916c45515e1147e183819e8a37147c2ee851aa4570f2c1e383c90b7211e42f68514a45317d42f88402a44f0f1c1e4849908f1479618491e4a44b170c0c252238a7614cc1f852218bb6179c23e521f842e08441e2521d841e08541e2521b871216ec36887528d4f0d843535219808611a42134cfb87e6199c334861d164912962528cfb0d0546be8d78cfb0d09484e3088be107e614d4206521184e630042528be0962b182c58a520d8c1e4682237c61f08de109a8fec2e1037947e627884b4a3ef09dc0ce51f18c1607341d78abb173a067c124802923d747c401687ad0151478e20683f08b1b163439751e1893a03028ecc3890ea12df63058b7ca3ab07d40fb8205040208ec1e251cb840e472a8e9c49b180207cc10082090d094746104863aa39707cc0fa8a1b22e50236138808d017947162df91b187121d3a331c6630cda46961398684a3330fbc1f987b38b621eca8cac4a30181463e104863ca2e7081c0b3914322e60682641c551190545ce1aa9172a2fb18840f9517384de0f128b8c5990f3545ae2ca879aa2cb0684187819ca2b3074c0ce515783a6067a8a1c20702ce0c3c0d0513981420082252c4a50d0544de0e69120a267182c12581bca2570fec82c5121833a0d740cf51138a260412887c049084d43ce1aa81a08897125c23e44478896179c2234dcd840a45c41af81a09b9700940944dc78dae1b7c6e1c5370de536f62df87509b630c540804d8b8c2206f26bec10d004535e62b58c909ad31884305866c8f6714d43d94d5388ae10626a7d1230d86181269cc58b088934d61848d1e9a6307dc68f81f29a530e1c07f85bd0309) (q (ReplayFast.packedGroup 6 0x406a819c225045640ca5edd17f17b550fe19091469763011c5d8543d8c1a149aa1dc46926a5069e0d381f9037e066aa1cd27b0b321132a1bc15517ad2eb640f884117594e5e01f9396900716a4401455d808e1572426c75710994e2601d93889afb00246be456b8c4615aa8f5c3b923d5054e3ac8152847b010411e54118c1e5042995c60b26554c8e01d9322890f1a449704261890e098296cc03b25b14de60239378a6a7011c9a944e38c1a138aa1ac0af006150ce05089c687d7139c1fa83eaa863055409f542f8102152418d8165028d50b61e3910aa857182c0dc51a187924682902c2252409474e8e98664846708cc1e251af84fa46ba9a1c6890c2e4672941c7230e2532662268424847b183c11e8c9926864a0aa14c20922cd509e16193eea39700ec8e55425808207d2941d283047a50446985199808646628d6c72323595076420941ca8470b1462053898c4a4e22a10c209283f1c8c31c541d8a9249a2a0dc2b122ad452e25a914b07c94f8e34493e2a6f3188c9bc53538c464d4aa07c2090fc55036a0784f1281a31da89ec2c91881355e277913d096a20e442090f90fea4f6c6ab5419844e0772a0bc221101903460c580d0a7b70a6c14193da81a30634068513d89de44f48a441dd88120a6c14387ed0fde43e43ee81dd035110260cf81a1037e07e420481a8a82b14cc36d5413833e06840e5921ca8230b8c12381bca78708641d74ebda7863af29d2c7f30f9e0b0c9d281aa8dff1d5c3ac86fea81f0f6c1ea91f8a81b0f4c57753d585864f52a05c61f253550262e78720a37f46fc8ba54078d0e4602594c687165150162f38682a8071c8c31b429385b20a4aa00c21922cd4ffe15581a0a7fb09ec05f455d8c3215729fdc4f318ed4fe641e9268a7ef1a3430253f58bf61c8c93c8715178e1f1e1d587c6a7e70aac91e53f183f21ffa99dd33b0e014f5e355915727ad4fbe91e92a727db0a6c0df8872a7d70c6c8a453e9871e1d4a9f3c7290d614f963b9913aa71b1c8c9c69278a7c71c8c35753e1a75a465c1e253df8bc617c428c91e2a7bb0b1489d53db833e06fc0d553d98c46477a9ebc53d0de14f563b89131274a2db29e9c10d01e94f462178ea6a79f152493c53cd8c36149a9e5c209033935661618d58a793002c3ba524b8586492a9e3d30505754f1611481e28abb117423285f7087215742144b278eee482c4178b26a6e70b0c9b953c3837e4a9a9e0c32124954efe3248700a6e70c849b94d59844e35645b653bd853648f29ddc5510642458a424c84909f14576190915ca77310bc74f53b7841207d29dacc2903414ece15e81069b7b36f436a46718ce222c29d8c3bd1aad4ebe311842aa75b08145d753ab8aa20c844d44abb99ee2aea17dc2fb11614e8611387750f9e1f849d051a18c4646828b4c2b922d2459a9d4c44f15894e9e1039166a74b0ef41425169833e07e40df9168a747089c9d0c1df181206a29cfc20703414e7631281f6a7371a5c8bb53998d5a4b0696086aaa72f0f14935833703dd2aee89b8abb039a0ebc0dd819f04da0e1492083c4893f127c9095395859206aa9c9d24100514e4631291dea71f2274143538d8e264e2e1c18752a713472c1039250a70f0adc0d052e58c3e4b9235ec6bd0d592c761618b1c92c70ebc55d826d12c50c163ad8304a2bb45748af538586360a229c1c2c317f14e061158080a6ff087c15e8d8aa64310fc990422d83f208b29bec50907e510f62b8843ca6f7052406a53798ae210a2418c58510614d3e3ba934ea6ef02bc03652558452357a90cc385049d466690c846924aa46629bac2c322754dce11387c8a6e34b6c0d64dbd8db60e246de536f858e1afa8ccd19908554db618686f2a22f115488b422d885a1fa20f5c1eb04594dae19081e2908b21142674aef95de4cb29b4c82f21e126de22789b6a6cf1cfc38e534ba6961b7a8fcd32d229647e23f5c79d0fd54d961b181f49d03003c0088e80a6c7003c0088e90a6c3003c0088e94a6bf00b43d680329edf13347b7535d899a3e4a9adc2790d094d662668e92a6af40947a0913321ad229633888a4a6a30fd49a847e58a7614fc3f25355843e06a29a9c57108554d4604f803089831344260534f8fc2302a9a6c1bd061206e29a5c7330c994d26057802ca68f02bc0355345839a2c528a6d14d096944fe2a4913ea6870b4c0de53418216034a99fc1bf00594cf61fd83e297030b1c5c0533b8fea225a999c42d26654b169628030a673176c2f38476a66f150c016533584e20f12999c1f9013e01ba998c4f1229a47e2997c83d23f14cb627883e4a65708fc0de532989de0f9a2a1c123024a150c01853278a66137a992c5db0bca145a991c20303e9475e1e291d70be2145a990c4410bed4c7e27392d2a63b0fd42278be0a637142c1f85319892e110a98bc5e70b2226fa5ebc06b17ae01c298ac237036d4c161af835d260a0ecc1af835d017e01aa989c53309c944f689e84b4a62310fc05d806e82c311040b08070a61f0b8c986c24903794c2e2f69309888626fa983c38d0dad4c1603884a300d54c0e1be83c4887710dc21d530187f60f925f1c1bd17c606e297fc37d06fe362a97ec47d24254bee2f3922124252eee215927b177536c61688db103754be61bf81bca5ef179c2f684e4a5eb1cfc38952ef8616049267dc4c525de) (ReplayFast.packedGroup 6 0x2e405788cd00ca075c0988a0103b227f41c283af049d12a60c68189011a147c0c78969095227ec13b818706c60f141c4859b13fa2334900827f258649f45058a030aa7191c6df44a98312063404688cd00ca075c2a98131140212a45ca91e9241d0236046875d073a174404680d70312063c4cb86fb134a0e8406182a12346227c39046fb811a035c37d802b033d1bee0c781890df61e0c4c9808d01b2267c06b815500ca075c4cd819f04ea445431a83cd13391e0e0c781890df622dc09881f9031e02340c480d7022e01944cc81d9132a215c0cd46fb8eba02322cdc385266902360468025033e023401288f5061601940eb835f290a058c2f38125030e06742d28681243e0df491c455383f20672046c8f50f060c2c032818f0312154c4ca859b06c60d7c0c4818f116e075c900808c8dcf1a2c357459b870a06240c789a1030e1e6c8b8923528b20f142ca859b134609b44cf84c30dcd154e47a80650312063c3c189a1116e17441ce85cb026226640ec88b3132604cc1b189a30f3616542cd899f134a12bc37d8553109e226438f48f5807222cc185890111ea056c0328187031202e444583c5070a476c47c81d911ed23d601c818911ea0012480c18f0312018c45b91da9167063c0c488b70009220e48080048f7723ec002477f83ca471c14b82f10bf606e23aec02501ae067a3aac8f900091b9e31f84af1b551a0603187d4895307644fe408d972a066a032cd25008a062c0c68065011a055e4658004811b12a404680651a4a061c096815700c608f40fa4157870e1a0413880890f5a001401986010612055a254c065031a063c192c8b300090c36016830929190236046818d00ca062c0c491f513c902366928065095206240c6818b13ca28043aa808d061a1eec50783250c421d442da8a090df63772192c065031206340c589e51a4a12a40c78969030e2982186cd2500ca12a40c78189031a25a40c589e5030e1894530408d8eaa063c0328189031a25a40c38d25031627942548681140217542e883a1073a186c4a481f502ae0c341838a0d011a1bd41928883141d02360c4818d13fe28340c78969011a062c4f285d50ba20e843bf8a0f0eba227c8dd86e68eff0d8c2cd8b130e5a1e6c0a3910f01c616d4a2547559a4a1d5430d93b6864b06340c485d707460e741cb8631141619d43bf83248eab06340c480651422061c692818b13ca063c4b484a914021d54530c64902ad1d560c4818d0316279431287bb141e1be46ee468183de09dc1b183c50c930c1c8ab44a9831a062c0c489e507560e141be838913fa07dc9ce8a011422186c31087bb141e1be46f286490c8a280c3408a0a80cb3494032838506fa01140fb823d8c020012032cd25008a01920f2c2e905da183c0dc415783ee07d4138836307890196692800500ca061c0f281170616062c0c781890bfa180446f88b709521d540ab933483cb045c185838703ca061402285b7047a00142fe86010eaa08bc1e28157065a05123aacd31037108f6022830b05d20bc419d91c701ae05120f2c387022e0c2c0f240658616061c0328387165a03e42ee818503cb07943008d0a83cb010425481e5047a0cec17644a985d20bc419d8b21238e00a40fa40658616062c0c4806529221d54a4c427f895209fa432c3e11ac91d562ca8755007602e40318005111618040fa47558f3601141ac80050c024072032c18900ca240490b406580ca011443283679b66133465c406580ca0d9c0c5818914c10d9e3aa835f06ce1abc35886870a8a448a3aac755293652743cd859b008a470c357549d8316063c0c4897d004a067aa4dc18b031200eca4d88df0009526e185818700ca526c1e283851116525aa4dc203017217ba991c6012645526646f92168eab061c032830b03160624a4a83c526060e14a4b875514c3296c53083cd14b9525e01d820703dd1d5691a8754a92b0804a49c1d1033901960c5818f0312524c01d800511be019445b54939766062c0c484470c36524425184450b32165c46f8d0b0faa09fc31c5491831e062445b9216a8bf1a34155945ea91b0d8c1e282752919523e13a9114a91b09dc016548b8c222aeaa44c387028d521e14592d728a203740a18145007e34a2a42c35f0f35520e1af916a89ab1354a2e5481801a1da2981c307260551fe11381a8a8fb183c4334b938c2a19e46144867846a2e4a167ca730e6a219a152c2cf054a0a52a3dc24923f951e63018295052e0c244455477822e48caa3ac007269d51ce17381baa7db06849f6819ca8e31a3414b52e3a5c60b6c2fd81baa8df036c0924233848608ca945d28b08fd51b698994518d32131a9b2cbbd28a1463e30d918e91270aac0cd48678e02224c433528da59a4a349654863904e1ff64318a728eff1dfc3fe501d808a4d9409f4f679ece133480e546b86220402a34c51b0a3214d41f75467870e0a62a32c205054e0682a30c1c928c1518e34c829484ff09fc05e546184020672a2fcc91052d517634584c6a8b70a143f69107257151661c282730789515e086800901a5515628081290201514e2fd85f90852131c264859128a314cc5dd52f58c3a4bd2a27c5890a6616c42fb544d97721ab2a25c4d70ae551262178416a88f055403643198a8a0c64378544586860e040a0544382aa0502a20c13f0b6e051280dc2250452))))) (q (q (q (ReplayFast.packedGroup 6 0x65c0c887f88bab178c0cb81910bea025404b824b08ed17466d78d21251e32022e6c5e30322064c2f585730e1e04fa2e5c5f10bc606442fa894c8b2f17c42f181910bea17ac34b86990ae625322c9c593191e31b411384530725164e22a928f07260894682458d8e1e17c42f18191032606548ce881124ba351a2aac6930529154e18b84a984ea075222dc68d19d9111e0e582a3033d10062dc8518874714f45dc41b18bf606c414a43a184e606f41c583c4872f0aac959432b8d320e04a334325838e0492191c7ab07c90c3639587310ab2164ca2842ef8086027213fc6f1167614f42624273837609bc0de426d8c2e334a130c35b03b31cac2c684d50e5d071e29c853f0989058e13d80c081fb1a0c94e868481f30d8439640b7851637b205ac5a90df21ce4046c8a70e3d021624b8445088e165c31c40838b0a160449e406586562e6a015c4110aee202c4288554804f00ac1c380830616009c0c7808d0316019445a920080cb061c01280b522420f12015c027011a062c0c7818912fa237c0158085000900ae0c5808d0312020c0c7897d004a295401380b7016a296c46f85d70baa0e8c1d0801302c6299403286b30056071c07e80f8838f2c54341402b880200ac41241c587c2116a032c18903160234013818f12fa237c03280f994be021e043800480cb03e441a88ad011a062c0c48a590106063c4be802514aa009c05b80b514b601d403285d70baa0e8c1d083970b96004c2a981d911121b9453381c7104a17340e2822722ea116c53486c501f9071e20081c707c21b1c53141d9a1ea1ed40e28401038e089c1f0917514c61b4453440f98312062c04680130106063c4be802514aa1f4c07c41c7880203f618583df07c2298c07e85390a3a146c17882ef0b620df4a28946f2595058e0c5818914b2175c2ea83a30742071c3eb87d3100221c4200826112960f7c52f86410c8a29a41c485bf0ea2378c3a986cf2341009e041808d0bae0e8c0c5818f0312004c136802712fa009413f8a5514ca03e43e988710ce903e61d183a1038d00ae2e681c6804f09b4041808d00ca075c2e883a307420e741cb85cb0316063c009838701f234a40c292250bbe17742db85c102c6009c4c288b51316261c4c8898d005600144bf813713061bf419181d9064a09cc12a92190c82068c39d81c50b9a22c20ecc5d707460e5c2e586430ce622bc39d4163810603e41c381851a5217040b185df244a09b404680650316063c254802504fe02f43ea832504e219a4324830d11ce29e4536800503b204dc54c430d87c20c32324c8eb14de29ec00281d9026e2a72186c18b18f235bc186864314fd12a604180f9070e061469485c102c602340c5818f131621944c3432393060c2c0f2877f050251bc19184af1311009e01380bd0faa23941388a6b000a29d40ec813715290c964c788ef017a1f54002827114e204dc53e81d9153d09b6041826d064a0e1c07c85c103090c960c5808d0312020c0c7897d004a02e452d826d00ca075c00983250346486452c822519090c960c5818914aa237c2eb85d507460e840e287d70fa62004438840107be0c943c08258864b062c0c48a550c82252c53286570ca206e467e426d84da062c04683250951154e0c5818914b206e430586830aa62992254c1890316237c8ed43259a5223ac8ed426d89ce058c041808d031606241368a5b10ca297a186c21f044a08a4677942b1add09b6273816301060c2c046818b030e063c1c380f9030a48942ee85b7165a221c8ed88f3116a23b44738027017223941e2892707c20d6c6bf86f711e1058e041830b011a0fb41f992d307ea183452d838701f20bc20abc27b0339020e0468083031606340c489e51a5227dc0c78967119600140ab89e704ee017405e92c30f5a128c4f983ed13de27c41f080470272356c20889f882af06340c5808d119606244f28065010600140c7896702c6129c13680bd04e2055a136c18b031a023446591da82c706340c5808d119606244f28065010600140eb8033172a055e4f481d9026e27b2041c08d031606340c489e5031e259c0418156811b02341c3826d06be061c18383c5061a04ac2cd827700ca04b40b18782861b058c046835f031a063c032812d070e061c18383c5109e5234324426d84da301c0468387061a12a40968173064912a61368163011a01940eb818d09520ecc1ac921902561d72254c08d061a09b40b1838700ca06340c3812d078a04ac25486fb04e2213e137802c861b09b40b1830d011a01941dc830926be04b4016808901061e0e0c6875d89521bee37d80048c9325b44b581d912e109b60b1808d070e061c324948c839f17e431b4163861a02341c38187061603e40968163064a1d741b183c5039e09b43bf475d811a0c340b18387061603e40968c070649058e06b81631659150e2508444864b4724174430d811a0e1c0c3830d06160c9405c92ec864b023418680f906160e1c0328187031e0c940c2812d02b6055488588bd078a150c13a826f1172076445d4325811a0c3407c85dd02aa4bba186c18d031e0c34057803706490c360468387030e0c3405c92ed061a018c183830903351bee46781d911a112a64698004861b02341c3806503ae06340c3818f061a00b44b58b9512da07640968970811b06340468189031e25a4254806313f6) (ReplayFast.packedGroup 6 0x4fc0a0831b0a9226a40f0842d0fc21f043ba87cd801a3122377c035015a164c0cb81910326025404b821f0cbe113c32d81410a9206440c9813f0636458c66386ef07962e9440046ef863615243778d2124b63452056c035032e06440568223843e0252056c03503b6357467a80ad19a2346c13287db0fc243e40d481ad037e0b0c69f8c7f195a065c0ca8b87005a308a056cd1b03f2065c0c8809524b2087c22780ad0fb6077a056c191032a441c87c83e7035a139c9d940359b12349c0ed85e30bea11e41d692af006a02b421687c1085e30d2056cd2703f202b42a489a903cf0c6c63540ad8322064c0a0403583f206440c9803508aa33c460587e1105a02b420b8549028102b621687c1085e312201ac1f90f9a21c4444911b072610543f3834906da08941118827105233c48838035009a1db201ac191032a214c1f18c0f032e06440c3819507ea00742498c1b015a00d40f38199074a0bf456c488990e206540c8885303f210b43e08051187e312460582250fb6441c87c88a690e306440c98a7900ee297a3e6c1f9032e26e411287cd085a1f042178c3e8f9b06440c988892235164e0ed85e30776065c0c983b50bea0efc1d6819508ee094492c87cd0432164c68d8d2d19d234646388c430ff208ac53c89b90142014460e92530781164e3e682190bc617d40ed847724b20efc1d6825103f2065c0c988710b2622c46b88d05191e316c22a8225116522c62c983bf075a09440cb81930ff222c46368c35044e22ce53c8051137122c61df83ad04a2065c0c98195109e077c53c8a1913721f6c028910721f230fc62488a7835249241fa83e290e3178c2fa84771aba33d46c98c7d08b208ac48980048f9b0efc1da87cc8b27164c63d928f1ae117361e386092735076e0ed83c7076a0efc45388b110e21824459821d076e1a6434685cd007e324a459c1f90be2178c0cb8191032617d401c942d00da253409f8c71116631f2458c8a703b60f1c0fc85f10bc6065c0c88193076a17d41df88b119ea339c68286091176087401c806d116a253245dc3b70d1a3422147c3c70bc617ac304939b076e15cc1478ae891730eec1da83bf075a336a458c8a718fe076c1e381f91162182445b83b70d1a371245bc3b5077e087401c9260916b04fc459c42d0a920c6c4d448b19a5a32dc008934e914f076c0fc85e30776065c0c885f5075a229c03a92af116234b46828d4d08fa08940ef87db21f2508c6f08ac505d233741618b11136601e456648b1876a0efc30488b1100200e410e861503da3712458c3c7115e2a4c30488b10072178c2f8875f0a320fc40cb85f5032a103401681bf19fe351466c8c53001e2db2458d263078e18241da83bf0b9a0872457c5e3076a17ac1d683430ae62ba2453d1cd007e321a44dc86111130c6c09f4871832e06441df83ad04a2323c1e1c03f0129076e0fc81db0786222401f875f10e122261df83ad0c8209440cb81910ebe0254438cc7118da31d46348227058630f22e6c5e30322064c2f581410ae617348cd48358bc617ac2b985ca900306440c983b5075a20444e443c3900200fc0fc81db18fe0f0a400c1f903b631fc1df83ad0c8209440cb8191012a0f0e6388c6d0517319c11381df0fb643e43f08197032a2e1ca3f933f1829076e41a81db15aa0a2c90a41db878618342f185f50c8201d423e937d075a178c320883518fe17d403a847d109e0efc12881f90bd615cc57488010b960c6c43881db1a3634842a88d3690e31f84367877490af1f843248774906b178c2fa864100ea11f41e18ac50c1a0eec1da85eb075a0ba442b8751068620d436f8ae90a1215ca42bc3c30c1a0f1c1da83bf0d1e215c01c8865a336087242bc3c30c1a0f1c34783b5077e181430b87cda4c208721e1c5f50c820efc3e68683078520d62f1819103260ed42f583ad06862ba42b984bf22da04fa3e6c84f0bc617d4320807508fa0efc1d6825103f206440ca85d302021d7c15e828b0206139c35b831b0dde200419f87cd227633d467c85511a211f363e587cd0fba21f40ed8d330d7e34da377c5e30bd60cfc2b946b78bc617ac5748b9b0ae50a2e15e884f03f2065c0ca8199005a20d40ef87db0fc243e4416828b22762ba467a85491aa50f0e1d685e30c821d4c42785f500ea11f41df82510be20eec0c8819505e20f0c50c8ad1165e2c440758ce119861adc39a82c5165633946648dd30ddd213e1dd83b5077e0eb442748358bc617d4320807508fa0efc1d6825107760ed468d8c1d19d2115c115883490a300e403643c387760eb417881970322115c1e18d9d245e2c5a427c229045633a241ac197032a28644dc801b15e520960c88ae715b920060cb81911136276a3fcc45308ae31ea3e9cd4303bd1ed62f18191032617ac0a0813f068215ca3d5ccad1afa33423c1c5f10bc606440ca83c70796040408182e70a291dfe88b8d3a8ebb17d42f58afb08851c3e34792f48df70eb495786e5990e175e0cb81910bad1b4632285eb0bea2ec422246cf8022003c61b46c585724bca33accbf170e30ca339c5f1032617ac0ca92f301c20ae426e46438c8619441df85f50d0a17c42028805190e11646b34651984e0fec6b346498016004460b4645843236ea321c5f50bc611fc2f88405032e06446b88c2b191e0fec2ebcacf0bae26d403e899a8baf)) (q (ReplayFast.packedGroup 6 0x2840038b0d00fe104490541db843e07e40ef87e1252a0efc1d682550032005c1dd8191032a076c1768b9502060a2c0cf83bb076a0aec37786890d1622ba145c4e70fc220fc0c981950d8a038426584b51b6a12f437741db8322065408081bb1a2606649798b87193d013600c83bb076a0efc1d68cdb0322065408184e7043e005c67b81f9006a1f6c02681db03be346a0edc1f908aa21a440c917f00fe077c60e80a10072310a026c1df18e100d68838c8719ee21a41f283fb184500661dd83ad01d20bb46a280e90006005c67b81f90be2178c1df83ad00320a2c163803518fa31ec3088d8b009a06ec10f82550a3206640ed428b802e33dc0fc8c311af634cc3088d8b0376087c0ef81990fc24bcc5c38cba806b03a4001801719ee07e42f885e3077e0eb41638035249a146492781bd0332087c12a81dba5e6139c0ed8ca517fe30720edc86103be0c6c19087e115d219d425f9176806b0b1c00b8cf7003207e40cb8035009a3464610886106360c845748d810ade00e46b08c4909e650ca026c2c719ee07e42f883bb077e0eb40ca86111b164b4c0dd821f04aa1984227819925e61bc402680ad194a043460e40ad90c2077c18d87e115d220b462f404d945a28ac35a8a2e806b03a467b8d5d1846184496881bb07ea06fc0cc92f3195a1eac00ec00900371e1c3b4401981d217c42f18197032217d41ef84790a3a006400d84551b3a0b1c27a89dc803717c407485e307be14740cb8195104a2944618803918c202844ba80eb138900662f880e90bc60f7c28e8197032a305464b82c709ea28ac4e38bff0036319c57a819925e5005e0fc81db006a013400c801719ea339c6788ceb1986007468682c709ea218418d8ae90a9200fc88b8c6c803b00d401c80ad0032005c0ed81f9051a164a00cc04d006a000c1dd8191076a0efc1d681950202040c175850d07f21b4c01c8865115d005e0ed81f90bc617d41d6801719a2331c66680ad255e11e4634822508aa007200bc04d07760eb41748019051a076c01a804d1b1207e41dd8197077e065400b819f037e075401783f5007e0a2a146c04d006a000c1da83bf152622bc01c869125320872145c28b05860b246aa428b83561f3c40e828b0eca0f8c22a8c96851734643f38c7a802f07e414d8199002e351200cc04d07760eb41748d89006a076c0fc801905164bcc14d8199002d02b601f8034803334ec68a85e3032e06442fa83bf075a11dc1288d4d0136089c3fc801c802f0b0c0ca8197005a4e0c00b8c1d0fce00fc60a4017832e065400b89a7002a284a00bc197032a006400b896e809b02b463f81db006a06540cb828d005a066435b831b03f2013468c8cf1195610240f082250fc231ec3ba80370f9901360ed8035015a06540cb828d005a0664427802f07ea06fc63f828b009a335467c87651b6e181c34986ee809b0a3401a8195032e00b40568c7f03b6066442783bf07760eb41da91d70d6e0c6c01783f503f2215c0268cc7193e10240f082250fc231a43ba8037001a30ea026c1bf032e06440c981950eca13c457783f7057a48c44218295009a165c444c69318c1215e6738cc31bde4cb2427c5f10bc606440ca8103256a1452146c1db015a31fc0fc85f10bc60eec0c883ad032a0a2c427828d0bf6181c28a810305e2349c14c831b10ae0782146c035015a000c0cf85e30bd64e6c2b988b715d20a341db484f87760efc0ea43f78776065c1df8195037e075492983f6815b02b46c38c86815b076c0fc8191032a02b40808103057a139c693884f0fce33c488b88690a9220645cf8ae8909f1f9c67a40ad83b6178c1d680ad18fe0a2c3038699006a17c428e928d027a1322145c1db03f20a2c0c881951136040c44484e719ea339c6828cf110d2213c591489b832e06442f185f508ee0efc1d6825101360a2c453889b1162007411282291a0900760cb8191032a077c50c89b915a21f6c88383e307ce0fd400e80ed005e3062458c3bf075a09440c981951ae211ec6558a791432031492a48a7914e35743fc8d70914f115422c8d9291370efc1d682510bc617d423b81910326065468d8d2d1a32331c6528455109e29e450c8ad1018a03b45784889832206540808103057a139c3f38d2d257634623f3cc0b0df743ec620428b832e06442f185f508ee0efc1d6825101360a2c63640ad8d3231fc01a85f10bd602b414a8299055604f427284c6815b00d434c86ef18fe17c405684c9027a0a5c1558cfa8517323c1458c708ddf000c1da83bf076e00e410e40ad89ce0af40ed81f90be2178c0cb85f5077e0eb40ca847704a2360c6c880ad0b261bbc0df802d0816194437d46ef83b6065c0ca83f707ea00bc32845938bc617d423b8cf519ce22c468240ad8bc617d423b8d191aba22c46b84035832e064401a8593012a4964227821f015a076c1dd8193076a0efc1d681950202040c09f8141057a139c18d854922c633a44f08d188b27076c01a859303f21bbc3f38853198633ac1dd83ad05d233c4673819703220ed41df880123ae33e48bc8d0d058e218418d8ae90a92491c62a4853900222ba3f3c6ef015a339c0fc83bb0322064c1da83bf075a31fc650813f02820c6c2a481e113521f8421687750f82003461f46ef83b61bbc66680ad1a3207e40c881930fce34ec161889a8fcf06440c98c7f1956) (ReplayFast.packedGroup 6 0x143417545978ede01fa1fbc197032206540808103005a0af427383f68b27482c3ba85490fe64e14574428f851e37122c6c197032a00ba224c45304cd0a3e14783df0b1a1a1c1408191032a040408186d30b26139422491830f69164e1478da703220654080810309ce0af492e83df0bc617d42e88003008e00fc54984790b260f7c9144593832e06540178651077e0eb412b86e48b1b17c42f18191032a351a147c58d057a0a3a2c6c191032a0402147c58d051e06440ca85d109ce040a2c6c5930b1a0a042f885e30322065400184490202040c28a86d31ad6185c29345938b1a0a043af828f0b2e473422493430c220f1c65a84cd0b260a6c9ec8045116e06822e8c191032604fc0a0831b227d165e1478597148516361478193032a16340708597a5e6132c14d8593832206540808103057a139c5bb458d99620a3c1408191032a16346ba887b078e1d7c62e8101020633dc00682bd09ce30b42c984b510821fd4144831b15d215249054593832e064c0ca80cb019a259c0509201192516361478191032a040408182bd09ce0a143f9883f099a12d2210ccd7050d0a3e0c881951ac20a3c15e8100851f0a3c2108cae8893011427244218d8a36d2147c449051e36d41e380050b1a0a1414d84208b1b004466b44218bd617c406184df0bc60eec2fa828906362ba467b86f124261ac435684210e0a15ca272c19103260ed41d688af06861226023813e88930a043af43f98bc6065c0c885f508f2196c04a421d8a1233ea041c1970322013405088a0809b065c0c8804d0106087402a899300fa26aa10ec1970322064c4c0807d12f9020e0c8819300a601e40288a56809b01340288870809b065c0c989af00aa261a00bcc1107f6312200ac017002a183c026821d010644cc2ea82dd08921bba041c04d0bc617d423c821d002a005c041840b043a005c00a860f09121a441fc4489843a005c00a860f0bc606440c985eb115e15cc34986ef0281102e2f18191032617ac00183cb0ae60502041c5f119ee17d4205860f0d660eec0cb819103260ed42f583bf075a1bd4549861d0e7e48241e587830cda469433984df0ca2475c3198931117e239447d8933127624d404184890a46213210ec3bf075a178c2fa804d08ee0a3412a801719ee17c4205868309ca08743a886510bae31f464787f9100913962fa83bf0d0617c420586511262243c49b85d70c8e323a10ec01719ee0054307804d0bc617d423b828d077e0eb412a81bd05ba112400283bf075a09541da80030c0a466c10e85cb0e1a190a146c197032200fc04b404d802e005430783b5075a0f1c0268449051a0d0c8cd88b6851b2ba400b801509ca1424969804d08920a32272cd27078e00540268449002e183c1da83bf115e466c10e80390a9236240cb819300da10b420b882f0ef22a4c0fc85e3032217d40ef821f012a11f42e892d309ce2c7a224c6910d1e22ba147c191032a144c081428d809a005c00a860f0bc617d46c388010dde11f2026c017002a183c34982dd037606649704015802a361c00b801519ee0a3401f85d5009a18449ef428d802a0a340c88193007e481a146c5e30322064c2f58573006b00fc0a04015802e33dc0fc85f10bc60ed42fa85eb077e00542f98035078e1844146851925a6113c23e844915d20c6c9cd8835043a0a3c05686151b161a3495586570c6e10b4272911b18e230745868c4289cb31f46118b0d189511262f185eb0b9a15ca1fcc6ef00090a3600a8699002e00d430883c719ee178c2fa80050dde4bf20f4c457045229ca01ac017002a17cc63f81e9006a344c6348cd1193e333466a84550012497c5784035802a31fc00b85f303d217c42f1851d0bea11e467b8193051a0fe401a8c23182a309460b8455140e2ae4064914c806b0fe463f8449195a319c22a803488930fe40868b870fc2281c5ff8c71057a2bfc64943f989e213d46db428d984231ec6bd8cab1ac204342798a0683d3005463f85f10bd6005c2f985e30a3a30bc96b84e507960aac2249470815b182c1db401998d230545ff8c66802b006400a804d802e214c0c88193075a04fc0a081e90b19005600c8853002e33dc1dd83bf075a0bb400a86111b16095430e8adf27bd00561d683bb05da006442981f90be2178c2fa83bf08f21474026821f04aa4a5430e8adf015a00546348cd1198e335422a81df24be2e4200ac01719ee005469f8c1f18ea355422a84f5006b002c5784015802e33dc0fc8015186234cc0ef93c90fc1005667b81970322065416384f514a200d451589c713ba1da400a8c14815b17c42f1851d075a0eec1768197032234ec63d8d7b1a3235746668d61058e13cc4ee80ac809b178c2fa8479002e33dc0ed8c87009a11546c4404d8bc617d423c85f10a3a0eb41dd82ed1a8a33645288dc880330eec1da83bf075a006466d8d271b1206540c8810309ce005c08082bd1a8a33dc0fc85f10bc60ed42fa83bf009a00e44578515043a4d0c909844f1b6a218418d8ae90a921232026c017009a178c2fa85d308f233dc2e9828b8be217d420586510dc9076e2f885f5081631ec32885d6809b06440ca81db009a04020edc01903b6331a026c04d0fda351415e8b95033e0a6c142404da2a63624026821f0032005c67b81f9032206540ed8d1918e2331c60e85d3020600e469084e71886))) (q (q (ReplayFast.packedGroup 6 0x6c114822718da18446c582bd18fe33dc00c84e723c5006e10f800f191e089468286111b1606e416e81bf003633dc615401b801a17c42f180a1003600841fa92d1051e1462111c07b03ce065c0c88043044604f600785d280f7079c048813d00f6076c61a85cd0ba2174e3ba91088ba3010c0cb8191044517360cb8191189600fc01a8097012a1524227821f22c504f60cb81930022214409e407b8eee01ea09ecc7f186d01ee0f38091103e01ec09e83410eea1f840f1822918b6187c244844f08ce31242e68b89111117363ba87e103c608a462d861f22be30fc30583c90c091226023842680f720bc0eb81e70122065c0c98015081601cc6328c4b068231fc61b87750fc2078c8af8229187e316c67b860b1822043403d84190aa2315c6278699076d01ee0cb8191032a01f403d896883cf024418d84892596079c01c85cd055631722e6c09106362ba4244828f0a92003c146831b09124b2c1558d968b1b18548c2448995d2178c0c881930bd612242b942cf808a0b3c00240918122163420592168b1b2ecc04844e597b61db2048c58d076a173427283ad068606440c9813f0966192401c8c5d001e02422e6cd510b1b13941da83ad06862ba42a48191032604fc2598649007216340078091051a34fa048c01515d21524048828d1a350246574854901223684146c42f225d02460cb81930642024463e842f16062a5c4e5409186420d0457485490bc6061c2fa87750eda1f843f98895105207840f191bd1b360a1c38081fb03fa087c1148803051a005c0488d9d0a1211e22c6c3b5075a0d0c5748197032a312c61a8c4518ca310c2c68c11005e173436286ce8b9b0c841a0877524961f843f98c3f03c646f49bf92288b1b0c841a085492792002c93987e10fe6492c62d81e3237a30fc3058b32897f08fc8be44b38322064c02384b302810a3e0c88193051d0ab602082ac851f15b414744bd8c1a467a1fcc3c71a150fde30693cc8683003445c42cf87920f2c3da42ad8322064c40882ad06822ba2156c5710f69038600d8020801b0384680800c848b1dcc0d440e1801a2ecc00680e1032e06441568c7518e61d7c12242ad855a15240708d3f001a06440ca80450f6a0b3c08142ad8c8e0032122c00d0bc6065c0c885f50082496404a824508ed00d60c8819300690036070800d0be63512006c2ad002a00345748197032206541fc8101005a2c641fb43f9801a06440c98141055a00540068ae90322065400183f9163204021fcc2ad001a03842f181970bea0efc1d68d151a7e172c675875f183e480462284791a7631d41278455044a02844dc43f781c20eec1df8ceb0ebe07541fb8d3a855b00340c88193051f011c0a04091832e064458d8ae100ee273a026c60722dd00365d8800c802f065c0c88193009a228400b8afd009e29da00bc07700f62b92006c28f0be615242f885e30322064c2f583bf075a065400a80170ae6481c90a8ad5007e00e415e82df0206093c28a84e701220fe4265800d09790a362a4828c801b132c2f883bb076a17ac1df83ad097e31c40068ca7055a137225fc5490b1a12fc258458d9902003463f8cae897f17d41df8839107643e44148c41082e322c21685cd0c2e1a0c31d44bd877e0eb41278cf918da30fc258883b10520a321fcc54907f233e425e8c3e87f3290c1df83ad049e15241fc800d190230d425ec42f163d00362a484bd1a42310c006920a897b152462087cf105a20fc20b8419089e013425c8c4e87f315241dd83b5077e0eb46338ca7186e31043e7882d051b105c20c844f009902466c28d1b19ea31f462087cf107e12e200bcd89051e17cc2e980170d320f2c1df83ad097a0944146809107f2197c30244bd8322065c1e14017851e00541df83ad0be6093c64383cb002e0012041c6fb22bd005e0c885f50ba64bac2a485eb032a00e408184e7088a48a42c685d7002e020c88b8c20851f0a3c259c56d0ae21392147c0e103b631142a48191032a34fc217841710564514145803f020631d4273828f059f139c07085d30efd0a3e6a0867319521334259428b8bd617d40ed8445002a06440c9813f10a61c2c321863d1a91076e01c864524a104f601e87c081c3038467b85d081c30a2c14785d3050206440ca85d102020b9c08180e1097e12f432385d481c306440c9866101c20c6c574813f0ade01146c083211a31038603a8c210502178c1da85f5075a0b3c4008047007211e462480a101c22ba41a183cb03b606cc8cd8d6a81c3065c0c98195097604f407089cd130625c40648caa859f01d46bd84ad0bc6065c0c885f5075a191c2a492570ade11e46c0874f1ad235c4453873510ea0b3a330c281032e064463d8c730c9300fc40045d1851e0a041dd8191075a06542e88102851717d42f8828f0ba6100c2c68651051606440c981950206139c25d80e10c92223a32dc197032626b455189d1009e2c12145c28f0ba6178c0cb8191032617d40ca8141008e011401f8479245200bc32d92950515196e0c88193051e05040ca8281077604041d681030a1a0bac02285d5097a2ba41da8343007e0f2c1df865b037245dc12a465b8322064c1478141032e06542e98101245200bc02280470bc617d401f8479172a0a2a323c191032601140a04643876a0eb438883428bab0ed41d68ae9098e1a541a145d18202) (ReplayFast.packedGroup 6 0x93a41ac60710691e061e4878091372e245ec8d9a9123134c27e4359828e05041ac91709113318c22c8b8f07c521f622b842f08291cce9d6819f034209d414741b383661cca43ac611037507d630081f490e3011433dc61b04124f2c0fac1f503e606848b2826f0ebd198e39f861d2412198c33d8d4a90df182c55d4865a2ca08cc8be4863a47e068242bc3f10ca2040c08d840c894f0254388809c8067045c019802d094e100a0c2c141030a0512117c04503ea07cc19b832d045d214e2279352845f08bc147485189ae4412427d2d70be65142425cb8909ea206c43e936e908b09f4184828e8f6f0d2407687b6908709f407e8b36906b1cfc30e8664838b12140e24825866a1c741c4829882a3161c1a98150902316cc23e480b858a2fe2402c37d076920061e592df01c90036006845a8ff3003c95247cd862e0a3a3e2c68b09ae13121b7c18b0b0e21bc1b747c18f7e02922bdc57b0f822abc2ba8ab28f8315dc2be8abe8af716042c2857b17951ed607582f902251ece09f8143008e15ca3d5c4af0b3e212a0c2c3810309088e25182228f0700dc3f4836300d907162d381c48b430bf42d0477f808e499a3b7c6f303aa09d48b347659dfa406c7fd475f86aa0dfc14741b18342067c14881b125f20ed23aec6110ea306e40dd819f033a1cce1c285f68e2312740b145d587660e9c0fa81ef0c42095a259c5eb24f6142c259846908ca130c5de85d48e1b2e046cd459788b208ac2cb47018e02078c399821f0ef91c2e2a88321190612dc41d87dd11224efc0f146fb8af2063406585228ddf05cc08046e5a2563912370c5b102811b4e7d18fad09de3e9a368c0c9029d05b618f85af064205b417d87388d9f0df40a345d9892e01ba2d0c0cb022914ae1aa9444874b0e9429580a48a47167c2578523108a1762015c5a1090600aa362c31b0e351ade217903e8a5314a440546b585fa053a353c3b307720aea131c3cb0d220b9c286810904c6132233ac61125a649fc2d982ac8ce705cc08146618b860e3c31286210ea1197e3f6883917b9196e22b8863083105a611381688ca3045c08146498d1e18749b3464787f647e2322c5490985190e4978604801b0034a2f45f7801a4e4a2cdc00d0b3508ce00682328beb0034a2c45f3801a4d922f8c00d177517ae00694528bc70034a2745d7801a4c0a2eac00d25150e8600683a08ba30034a0945cd801a4f822e5c00d26411576006855c8b5b00344b14593801a4e5a2b5c00d2395158e006856a8877003421d44b3801a4b9210dc00d043511be00687b2883f003468b440b801a4872202c00d24750f1600691d48787003490f43bf801a49aa1ddc00d19210ed60068d1e875b00348b94029801a00a21bcc00d0ac50d060068926859f00348fd42ad801a17da147c00d07890a2e16f91ee8447019c94041db807e05ec37041d788aa440a0cbc17315f20656081830b0251064e30b920c830f1ddc417818683231a448c0418788aa10620b7c60d0da904f63ba87f31b35033e2848da480e70c842e9401788aa105200ac82d21e100362f8813d02de0eec30686f1019e17ec1d6800d0c220bc414a8191032600540239207077e005c36886090bd617d40ed844d178e1a9c3418073072e30a20b7c015051e0d046d3940d1acd04f60678073002a0f249fb8dc4819f005416784b280e7005400b85f50bd6186420f85cb08990066644879f019d005600b8197032617d42f5844523821d7400a4017802e003c00c8c53032e064c039806d0076005200cd3790031005e00c9379002d00d64e98298802f006401a80170032065c0c9801500e6315c8d68c5c802f006400b842f1b1a00d400a91ad1b2d00d60c88193008a20443da401780320d0400b82ad002a05bc01a80ed01d61ddc41782ad0322064c01f8811240e04f42c9828b028104f692c844f082a361201ac13d006905be0c98195030e27c200bc01902de1ddc41781d7002a088c8d68d2f002e365a111cd8d002a1ddc4178d2b002f105420b844f0a92005c574821f03cf0c6c2e941d7803206440c981d682df06440c9816f03af0114932416f802a05ba0c3c197032a2854027897282df324c8d68c8a827b065c0c88193027a2974027899c827b065c0c8819300aa014c4be409184124ffa00cc01901223404693410f89e2482a03dc04308dd00d60cb819103262b2c52b8051132500660f3809100f60064205813d006a480463e403583ae0054007842f0ffe00d420a83b5105e088c3bc8cde806b10bc00781970322113c08780350136152410f91612891043e2e98c0d0682065c0c88187032a07ec0fe8c7f18ce05bc0278973021e26720b7c3410322061c0c9819514ba27c4087c3790b5a05bc08787c4876b065c0c989d9160e013c556422383ae102c00a819703220f0c2f183b50bea17ac23c847d1916182430a8405076d04f600c81d7002a01ec00781e7027a087c00b844f1b1201362178bec803301ec00781e70032174a010c6190c09006e30f84888033087c111807b001e079c00c801b008e109c30c8c8a80374fc400b401980f6003c048844f0032119c00d82250042079c03d800f08ce4fc402644058c7a1a34396404d8be217d467b84050ca2196a010c3410c3e0f246788777103e2e240268d0c8037088c6434019843e088c03d8091001a17c42f185f508fe)) (q (ReplayFast.packedGroup 6 0x5ae245848f13a902d60c4818d06ce2812013c27d0d0a1a0c30a8641062e03f41e486030796068431980270d5e2a8437686f3259e11d42f285dd0a4214dc2d580b50ae605ac07dc32f0e2902d600180b506c6222ca44828e816b1acc07186030d5e0f2c001857b016a03ec1b3818312ba24ec4b2891f128a258446e875909161bea0c1c0030c5e060c8ba867d1156173c1bd866b1272122c4a1437b9236122c48e418386d20dc41bd83b50ea903ee0018933127a255c4ac89531106122c37b884c804f09f40d083c70d060c5c29e8c9d0de2060c013858901f60c5c00180b50b8918be2d185af120917160018140816b0e1c05a40fb84fa1a1434185fd03420c5c29e86f108ea4ab401384db0bb60f2c30183c70c2a1b7c99280fb1b9604042ce866d0716022410d87d48b3b0f1c1e4808b08f103ee01383c7062e14f4378827d0d0a1a0c0d084750b124ab426d8c9d01f511d618b874b078503ee18b853d0de2060c00180b50006180c2fe82ff03aa00bc69e82e50dbe03ec0a042ff8bfa4c3a05ac3b50289009e18b827d0d060684342853d078e32743788183079603f415684df0186037c0138025247a058a013c6330c2a0c5c23a802706ae0b2a013c27d051e009c1bf82ca804f0da43a4859d0d66180c2fe86150c82348c3be85b90b661b7c1be82e303aa009c05a89431182244447e8941125201dc17f40b58b8a238447688f111d623cc471834f0aee02d22e2c48b0b0a1714028815312b62594292867c8b8b231c45e88c511920d4c05a44758c0617f432188e50b8a014445f4183879617f41b18595051e0ab426f80d903061a04017930f03a9060e00184750306093404e45c591ca054c49c45ab8c0617f46e386ec8a8317f41be92f885f709e431886848597000ca2040fd81fa0b2c0cf80fd81fa0d8418992b10d4a1a8c3988aa10de6179429b8541199e18bc318819d02d7148435986f5078e18041e485fd04fa1a0c147873f22f20e141c3866d119601d40b582fb12ba16ac48342fb8b92171442685a9120505ae00182fb0d3a0f344a8888312b205ac46c469d800624d43dd893b02d6235233ec75723d90bee49f88d711fa25140b5c0ed0e720bec0b545a18b66051a07ec67d01f914b629685a08cfb1fec33e87310d3a19f43fd873112dd1fee33e8731059709f416586848e630c4c35186ec8cfb181c341827d04f20672315cf6f208903f631580fd0d1e1fec1d983b90cfa1bcc2f292930e6119f607e862b0e462a4c33e47fb81fa18ac549868281fb18ac95880fd0d0e210c165c6310341044616583cd156e27c454780cb02210b2e5558a8d152a0b2c4f7473d8eae16a48f6837106ee2a2a165c2f70e7a0ddc0778283115a1fec1654975831628cc5258a391462122c3ab85a90b0a0dc48f6497194422d4c5438b4316c62d240c6858506ee25b63ab85a9091647b2338c6710e79044639e867102211cf61bb873c81fb03f494988438d0a0ecc39540fda56218ac37480fd10861a7613c819a8c5725c437886ed0bca1a74302862b0d0a19f41d9861d12d925c61dc8313062e25be3428631033525b6396872f0d3a0eda39cc37b0e7125ae34c82db12960a524b4c5df0bda145a211c6230845258e344861725052536a31894b84e64b321cac0470ac2177c2ed880f072a109249bc5610bbe176c42792d70c3216e464c45538572459c5b985530d590e5e22d9123072d09ce13981bd24821d7a497c219087e46b2493c5ff0d5910062fd86ac87df0fc420083ee9097045c08047518ada130a33fc591055912ae27784b48477165426e4181852a0a5c18d82bd010504ce2a8943e80c317ec3a8403d8476239c01e884b00bf0ae426b86e30266039201ec00b1cbe002c0078dfd11ce2dcc0e4823b17be0ae48b38037007a174410c805d00be0184072919101be132c29f84db124e0b8400586110c16101c12c867f09560ab40c0810909ce396400584b510720f5488383e51c9d249e47382b90ba22f7c11d916700be464417080e50996085401d81f9001647f41d0821f0212139c49384b510761f740ef8e3c924f002c72c490f85520a5c1dd82949203183ca088273051d23d612391fc897f0df41c3813e87a31d7c1c5813e8477239c42582b9097e459c10c81f90ba223d411d91cd001600142fe83c90c0223ec7278e5d001622241e8928f1ca123ee1248b7d11f30e240de48f58016397c25f88e70016459c15c85d10432001447a85fd23fa091c70848f585722f7c0aa91909097002c72f46dd82aa037a312c32105e512fe007800b1bf908ee005800f0476380c005800f047637dc4739167041237fa11dc8e7001608ec47a820728c24e9c25f9497014607cc2fc85ff0c4a465c0d085cd0552175c97f838323fa1b746e38e4f1cc238547368e471ce638b422c884a8477239c11d88f5801638f211dd46104761732477c0371919239e008800b1c3d237e24a89b715f1234e008800f001637ca467c2f103920a3a466c3ab05aa0752465c5ed236922ee3068509099222e626283f324fe16cc2c4922305590876348821c916f17b42f2844482230be40778110916b0dfc1da4529831a14a22ebc3550bad052e247814a8fb3031c1a68b350fb20292459c5b3092e0ab2458c201051e0e0c1c681f6915f00f42b148a78a7a50523f5c2850fd6515a450c3a70766) (q (ReplayFast.packedGroup 6 0x1abc9f185fb0d0e1a2c3788b3b0bca177418c808d014a039c0c1805116c22d4c5108b4916be2a1c3ac83530e42063424588a310ba16a42d38b630ca62d72028c27d0d0a18cc3418615016a03bc0288a4b149228cc4fa8a45147228c43ab86f90b52122c1b7405184fa1a1431981830d061904066834702222f345df8bfb15822fc4245875706e21aec2d480c710b62e0c3db804b00a2032457689df0efa022c05e4111868e1c8444c91b302222fcc55e86f9018e3e5a088c11115860dc437c85a90e75044606385c6819b060c54d8bab17322e9c5d48b97069a1d5c2d487210916173c29440b58c66185432080ef0c6602d44fa8975148902d63198183031a02d40638f94816b2b0c1b383711535029609786af062e0ed41b4838107061a1c37885e51676190406680b5022202340c18367014a292c5198a4512da28e2097c3170d3e14f494c86f082232d845a98adb16922d8c2c185af091619f2066c317100a0ed41c186b30de22cec2f2853d011a060c0668111014a2d7c5b186bb168504465258a450d7628a2066ca91157a1aec56140a585fa0d3406391b880f7021c13e86850c66009c3418615062e03f426586af27c617ec343868b06321bc459d85e50bba01ec04680a5076a22d41c1877d10aa0012052c4cb030602940888135019a16ac51f40cd8222132c0738183026a03341a682fd025e2ed40a783fb07e23dfa09ac135025e052c1e68bc0829703341a6814b099e1f04423414b89e61f6209ac5ab0311044608882f7143d044623a862f16b1029626581830d3a02948d886310eae16a40888a8515122a0c4f58a8109160d2ca048528822304440978ab5079a2aa2097c0cb05fa19ac1a7889f23460a82088c9f1079a27ba052c69d014a1aec31880ef8ca649c424485730285029654783cd151901ee18b827d0d0a0dac18b808701fa09f434284cb0d5e1a1c37885dd0bca0c6434593e3004e029403d40c9842e17d2052c80504fa1a1426580a5092215ca052c0a5070e0f0a052c143011b038c1b1808c80f70c5c04380fd04fa1a1426586af0d0e1bc42ee85e516760c6434585fb27c618cc341861500f61d3c329927107060e9c24485730286038c046d23d0f3501ee2ee85e504fa1a1431984cb0d061854320808d0ae6103c03d8047084e300405280e701de3e540c181110316160409a80c9025d04d62be848f00a210cc41987bf02a20534066862e825f062c2be897b0da225e2088c643031e06344b340ef84fa1a1491e80bc814b0d8c09a812f07220a3a046c6410296004c046408784fa1a1431980270d06190418b80fd15421bb437992ad0d66181c2f285dd0a6e4a6434786910d821b0c37d814b002602941b1828f06d2021c046c08d0aea15fc2be8bd2811b0234088816b01de19ac44c889f23661ebc39b91750a5a1bdc2d48a4c81df03bc17bc3cd143903be0c682f70b92122c8ba8b4b167e2d3445684af01de13da17bc7570b0e47b42d18b6482d705ac8ba88ad0f5e06240c6852d0cfa122c5a74189879a28d20b5c5a30b522ff2088c111079a2f22088c759022228945b58b6916a22d1c0c6848b01de1eaa088c66b113e1ebc29683cd146d02360468b5b148204445ea408d811a2d645e88a3f16f219c4296408d811a2d5c51e81118a5a2294335408d8b461bdc8ba88ab115a173c3d7871f0cd60e645aa8a1f168203bc089408786c60a3c1b48641010e2f2c5e78bcd16a615e42d186f722ea0d3c046408786c60a3c1b480130c8204440c4816b0906122c3408087176d06260c48bf117de2fcc52287590b4606348f6418983122fdc5fd8a4b170a2d8c2cf8759031a0bdc0778806831316a42c39175031a0e744558a471492173c37b871e822315dc2c18bf4816b06240c68a04814b09f434286830c6617942ee86fb0296004c320857b01ce029408883b507020da405a82f906cf2abc55e8ac312da2a9217cc6310d3a16a42c39175115a1ebc17c848b151e27c43da8a5c85f327bc2968a828223039c17c83670c621a74088873d150a122c54142f985f227d45578abd15862a940c6896c814b09f434280a506d70da41e142f985f20dac1b88b8485f32eac1bb8b70814b09f434285e50bba1bec34180a5247a1f541e1824d010e1df2052c6330af609f40a580130c82124c319827d0296004c32080a48297075498683c2814b0be40a5834d019a1ad405285a9237d052e0a5837b08ea287a0a5c18b0b8a161c5b58b6f1386167c3ac835302951bee13e86850c661a0c30a857300f6011c2138c01037a075410c87d5005d1ad62d5834d019a1ad452946d18eae16a42c38831091617142d589d68b0316041bd45c58916171217cc6fb16ce2d14511835305f21b4237dc5ab069a033435a8a4e8c8718c4321869d95620f3455346438b52161c8ba88ab0b9e190c1bd866b1509190e245848f130918c655b83cd1555124e0c1863109262abc55e8ac302d6161a249c18309262fc45af8a4506a6190a249c63112e20d34249864385fa031c0a74493949625dc51984930b0d18c60c7818b131118be1e68b4e8b8b2d444e0848f0b0d16ae06685c68b0f16a433e458186a611d45208a3b144e285c4b98a1f04be200a23ac0c90b8d0dee5ac8a3f17a22ad45bc80ef0fb1060e0c1837b0afe160455a437b83062abc2c38bcc830715f42c185851581) (ReplayFast.packedGroup 6 0x18740d581a9057a087c8bc89b70cd916d62da86c08f771eec4344073844e01ca3fec83d23fd00d618d80348ff70f6c0eb47d98eee4da23e6c45309011f1e22a933c8f07142c3c147c196121f2a3ddc5490f751efe1fa94348f77139c96b46bf888e0f0c44946818d021afa3dbc69305ba148a3dac44f263d1ebe27793008f5b001c3bb46638cc6067a3d5c2c517f21dd414d87cf033e06fc04545458c1a144c88991e30a8a1b6a3d4c3b123211d5e15487568f2b0b1ca2d4213839a0ebc10981b48f071a2c45c83748eff1a643b7c50b117218b23acc20927d91d5ea3183bb25951d56155868d08b614a424182db091e0d6c14b46718d2219c23a9c2af22ad15662ac84d48e9f4b14017473d8936009a33fc4970cfd1cee25d93268e73142c2614737a5461cdc8528455211d1cde22c845720f91cc61908420838b14940e245a79bfe10bc72944f986aa0d0a0e2c5a707c2071441b84f88e4316e415646758b7219d423c471f8936199237dc691098e17cc073465f8b7e197a37cc60b0cf91bde11485d28da7258c2df83768da30824a1246c9a31647fa361c7ad25860fb202bc0a100ad1b0636a936d0dbd1aee28981088d6b0d6c95f446d88be11b21f4c3e9045608a47fc43e99df6089c781408d808e15b41f4842522020232354c69909fd06560ca81088d3f4dec0a2435d87e20d742fd88110c591a7625192f088d309d4575408d88d20232340c87f0f524f4a0a8c04702a21864023855d084d054630c8439086a05442f8467d8d160eda33ac50105590fce316850b0bf60fca1b3d22506cd13fe30884c509fe1322338c60f252e142427f84c48cd7456c3bc85c48bd7011c2b685ea8cc706fc9ca465f8d9246c2321c00f001637c2319c00f00223a32318c29906aa0a52233c439086a0ab200dc46700361dfa237c3212409006e233846f08ce006a317c5f7255d18ae0e481cb051d17d60e481cb02d617422f1c0af0f05165e05085968bab09d43e64231833a067c0fc829b0c4900a6118824100521d7ca124445892e11122e7c7272489173606e916a8b93113c24ac21f09290c3634b82990e361c5c30e921a80cb0c341b080648b8f139c57c45c5a2be304c62045c3964a47141f945bba8a24b349658145290e520a2d7c45917224f12041c2c50642020a2b1c0470ac516ae2778bac8067224401945a9808e15c40a345238a460a522d1c3c723cd167601281008b2b082c01d85d48b0f0c2418794628b0700e4a184581844a09122bfc7270c7110a693d842908720ab2236c46d055903d632f80f48afb1e5403f457b862a490a2bcc2bd269515de43b914510bd15d618d85490c911556644879f28ad14b6265814d0c5514a635586af0a7a448a291c27305311486a2a810889ff1624911867489ef0a5c1dd855487a30eac1e844cf89b25132249c6070cc5124630588fa891f0c24467448b840a22c2244c3170edd076e2ef81da890f185ca1043778c2e0dda241c3a9119907d600181f488eb1a5c41244738792502a22ed34523e110fe2e0859c8867186c8e840b786fa02da20dc30910090f362398d72876b162c45943ad8c1651ea1cec5c327d10e6631092d886f7185c9fa43778d124e321b8d4610b990dbe90880b486d7089422a81a9230e10521b4c9690bc50d9e36f86d7264a25a42de8537055909c612982711436095a1aec60907e10d4e1c5838502010d3e2dc85bb0cd90d3624d866c80df10fc037434b8b720ab427f8476868f14dc29c86d7020251a218cc4cd0c8d06362d3818c85fb1b4c17e901309e2407a17ec4f309ea403217cc2250452408a17bc5492231063629283e1090a060e4248808829b4f8c0a6818d0d121c8c354831306ba060a167c38d06fe1c5213cc5bb2715086e24b88b3059e258a109c37f0051063639186170c6e4f8c34486a90626086c378818d26a6084a0c6c72304364f8c34486a906261bc430b8637031a1c6c20d8213829a086445b418d84261a2439186a927c60c4c10d86f10bba06341c187530cba0eda109c6890e461aa49f1831304361bc430b863712c61c8c30b86890e2a4f8c0a686a9062615c41a08213116d086e391861727c605341ae86890d520c4c10d828f0e820ce438a421b842205320c7c5750a4506369f1814d03321a2439186a927c60c4c0a6835d0c2e060c31b818d031e000c5b983c3254e45c41c1838f027d063e1e486170e461a2438a89630672162c10d8444831b1c8c30b86890d524f8c189814d031a1c5419c83c2831b17b418983c3062606263a086f08307185c391868904f20d0414787150e8a1d0434185ed0de105ae15b828e82a3162c2d882ac829f000c04e809704e21d7a0a6c7230d121aa49f18313033a46b430b87230c721284344827d056e1a0c147814b8e8a04d61a08714825f1f1c3414111890e0b74307894a81fb0b8c169828e81e34cec6cd40efa78a08a43fe87da81cf1a4426440cd87f6114c88140c992920eb405140c78572039205ec225224a302a00cc009021a006205ac611037102960aa91c0811b15b402383e9084a17fc232845d098e13240c285330b2a0ab2045c2c50355021e1e58691253101ee277914e80a328bc0788a10804f0684013827d0d061a1418b807b00a2148459b929d0de101ee18b89bd253a4b3a028c27d0d0a18cc0138683062e03f4043807b025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4362081c1e907ee04ec28581030bf6132486b90df21ba152432d4103861604ec1fb81e90346103c081430b82760fdc86883750a922cc422b90ce82770fdc0c881e906163f047e18fbf08ae08ac539886b10da20b48ad813b037e3ef4953887d1d310c2e1fb819103d20c2c3318759058a3f82331c7750f9e198c7f68ff300e63ee2331d3dd28463ed2185cfeb1fca0c2c7f443f787ee06441e386090d220edc3b78fda87ef18240c883c707ee198c34583b70f063ef2331d06707ef18240c881e9078e0fdc34583b70f060e7c3ba87cf1fd2508c7d9443384120324042843287ef07a40c883f6877b202c1de808a87ef0fdc3ba87cf21ba0b14a11875920950fde30487750f9e1fcc7f390e90ede439c04185ff20a2011444141918cc606440f487090e721dd43e787e120c60fdc81981a9037e06740fc8c0b205d1ce63ba886b0d22142430683c720de029c819907308ae15e49f2470983d2064433186a98eee20bc3ba87cf0d5219f4164907510fa3af409d46a9861a0b24838467d835606b40df93cb2065198e9ea81e88b034d3c166cc090b01069e0cf948f0341064630483c7059a1a441db9063078e18241668691076e07a40c887750f9e0b0c9c1829b034e411a0c8c3c703210b361e381e90c120b34331867d20ee1824320868b0f6d19f63ba87cf227a419c33e90308cc70b34304862103da419a31bc2af033d0b360f487750f9e18241e382cd0c6e0edc331905308de43aa331c3c70c120edc89e90468c6f07a43ba87cf05861a2c31b8c4120ad069e11281a7269d18de9c1829b0eea1f3c33142cd8c420b322adc45727010a963048d9e843b142494b860d0aca0a9434c821c873f0f1c2ad430b88ae08ac3e093dc82070f1c285876f24fe4c6c90185ff102211f491087390b824544081830b05d60e9c1d5872d094a18dc31c839f13610b3602282cc861b4f9483642cda4964b6c58e41e983d21a6418686110ce21aa429184fb05aa0b34891877f03da0aac1cb85ad25961aac3aa87090d7e1ad23bfc30d03d21a643088523057a1aa4273877f0eae2aec7c98e5f17fe3f7a193d461051e0a9c19392ca883f0cec022841f25aa519491b4847859a0b545ce840524ee0a3a379c6170d3215bc6d2833f242a486c38e42a5985e1a6415287c509a61bcc8ec86c090631a64617910d19f5202628f82f08e031a2c0f684d717be0ae413f892683d307a4067830d03d21c0430883c70d2a466c79e47018c220f1c34a919b20c61c0430883c70d2a466c42390d12722433c7ed90d3208e201445492548f6f0f1c3db47018c22367a0f4c30d0ce207a232cc5bf0cb211f22e1c44f0e0107a60f4830d1e2e3d1430888311e0e18441e38f410d16029c79e44ff8bba11f20f4c77510d60c3430883c70b8613fc345906b20d2418c2e680a720ca07a481744ff8d1618443c18777105e1dd443f83c709fe1734053880921c2436c7f1887d100a4ef476e48098eee20bc418890510fa412227fc61121aa434c7ed8831208e2024867936f09ce13fa2e1d0670eee20bc30890df21a220c482580c91db210bc43e841521ae113c2e149059b223aba3dbd075076e41c2322c4cb0c890c3677f87b7061a1ddc417869520421634811887d114a3a9c2168219235a409247ec30f247e0aea47dc209258e4f2c679861b04fa30a2186c777105e1dd44359029204e409434590210b1a408c0f4887d1ffa032475340659b4a2b8c2b7833f00ca0c32404c61110110d76285835c90af49fc42b41b1888e06c23fdc3d30ff513de01c943689671a4c27b43d187520f421f9c4b307e510a630c84289177126c94f47b78d2222ea260c68b09811cee30787b68da3186c36846f98b121cea2e6c3cb0df112ee30b941e87ef0f1c1fb436989760da224ec35f0b9910fe24e843e900f183ca3942a58d260a921a3c5dd068d0e960c583a4819b002c06645c38c124cac2e18d688ab7182440340ef88ae03ba26ac55b09a91e9e2ef930881eb206c88387a701e923ce2868b39020a132c9a048f1989a31448e748eb813e026a472d10b1d6d238e0529336916707e418d88b291c33de4266906091bb144c57c48d7807e05549bb48d5863631623dfc59109bd00d63b980348e2706fc3df42798e2609e438d48cf8b16110a466c4f12459232670b8a931c25231e0d281de918307e43e848ad8d1e22b245fc045239922f62858da4917348dc0a348b58bc2455436e47d18c2e46b4a0f842d0cde1f42459d279198a46b2458c6170e4649e48d6941f0e2a128409748ad8c1a1812455d27904f2258a167c6170d121c8c16748a588ae1052412c45310491b162a486c4843b142494b821d098a17b4408910c869b187439f8607069a20d22d1c5b90b45228e1729178913f126c23c4899a23e216a2c6c3c70b19224677b84e31e85220e1629371229121de2668f8890bf13bc8a5485d858613c44f04793844a1e4a01ac227006a174a42dc7cf0fc21712401c6071005215626584aa84e309c40f9484d8c1a4682260c4fb0981196e115865a8c5b1524316484989ae053217bc6e30f8a139c17b48478d2a1dba421c55116611ed659887b5241520de2e5863a90630c84418483389ce15240734831a7822ccc2e9482595e232cc59848098c424b9c995823f235e170c33248078c421812402c2c717f1200e87c91070e7e) (ReplayFast.packedGroup 6 0x11be1e38005008a40f21bdc26b29164052135c3c709f61414135800508de003c217837b007e16047a283210aa251244d4882b03f244c49c7437b801e0f1c002803f0b023d0479e868915ee2164391843b029a3cfc9eb8f43044e0b141bd446f878e0014135850509f617c48ed803f1dba39e411283f708de4eec76d93a91d3917c61e3800523b600fc73c83f71db618349508ed488770f1c30692a084d7141402484fb078e001443d843b1da2003c21790bf007e0c8479b924b044a020c7e9826b275242f221dc3c70092001429d842f007e3cdc02490bb08762bdc85c453b80923b42282c3c70a76476c2828005008a413c75785998aa20a36007828c8b0f20a4a2445798aa25122282c3c70092141229dc3c723b6001401f80451e0e3abc0078777105e21f48248af72095141600280452081029e16180a686f71fc43ef831b03320dea27dd48b09f60f1c8ed85050a763a9c2179029204a15441909449135220ac0fc914522ce49a47b1453b878e476c753842f0a761824811902520424a1c77f845705f22304947453b878e409442c90208a0b012480c44fba9160f1c90b8ffc8477038c11d80de898715443da437585860dd221dc8a5105a04ea1f9d3a91fa90e7e18d90f926aa07c21aec7f522b609e69d8808a83030af457c41518d2a36942b791050c2e4c4c3928278814f0d7461e406984fa2f1a024cd870091017e30c91988093017c0a8804900d2017c2b680a725ad05c60f68f40811b1cd4386406980be0f1c0b880688093017c02486270ada02342f5880f24f611940c28599055a13ec911875080d3017c03481518ada011c88083f280d3017c2b6808d008e029c93684c909861194345867f030a134c03491650342033e1af82ba814f017c023808d0ada13ec2828151087606142cc85f10bfe131c24e81a680bf017c29d40919b4a15bc455405f80be029c048860d0d221dbc7e540918122017c85440a78122017c854805f078e033c348860d014e428a067c05f019e060402f80cf20b60b0c1cf903c8a1748f447e92a6898300440078e8a8593002c0078dfa8123017c16484c1214e024485144c180be033c16481818d32429c155818120790b2602f905b0592017c06782c509810b2602f80cf0592416c81e808321550b2602f82c9001a429a164c2c900be36942858fca8593017c82d80cf0592017c1fb903d09831d6485140cf819e017c80a805f0ce242a2067c0cf00be40542c3805f064f173485140cf80be15e4067901500be1acc308894d05aa429c223832703da16b431487550d7d033e02f84c10a1640543088abb019d13062608586819f184406792d28b0f017c85344c18af2017c80a805f0c22522c26084e71f961acc380905b058e394485590a50d023e12260c61125a6478c93f8811098115e62bc805f202915e634a805f078e18448cd90a28ab715b4023884e8a77017c797413d864204f2284c3210ded13fe14c8d29028512ce13d8bd6895300447b240cfa4fe13fc8f1405f80be033c6c88011001e3a3a02fc0cf1b22017c15241dd844a07721fbc2c5073f0d743f3437590c20d760fc93ec861b089419081dc80bf017c8e6430b8016003c6fc42a5801e3b62130c00b001e381a115c68b09ae154a10ec00b001e38120b4c00b02d107a60078eaa8323003c7534169801e00f46fa4103858a4fb2067c0cf0d2218343b78102819f033c2078757020600340c840cf819e22f408140cf819e098411581031e860dd42a480cf043a07a478b8f451e7e0b1439a82a51e0e0c840b442a58192082473c8ba32891040e06781031ded08ae0678f40843b033c130858d0d163d02081c103043a08ac379821d00ca040a10ec40f020608ac10e80cf020607a413081a301d23d0422d82ab25960c6c1be82f10b0e224c0fc82090eea1f840f08f0684c3033c79e422b819e040c1e386090d320edc79e413b8f9e1f849d1410383d2033c9ea8f16819f040c067822b0276040c379822b00ca040a115c2a503d204ec081869504561aa41ae422b854a07a409d810304c21a54185830d117a3fb422b822b0fa207e4104934f1f710c3686c830d1fdd0c2e1618b6d163a06fc9f2822527964152152c1e90276040c13086170d2a0a94185839f0e4615bc13c8da4873f41cc1868fba861707a409d8261058a1dd49f287590f9e310482442a583d204ec13082c9054a0b2458e93e50eb2089482442a58eea1f3c33e4261827607a413082a506150d7683a8fc1061b18b432d430ba1ca156c7f442a5827607a43ba87cf21ca4dd435442618276040c0f48261117a1dd43e78fbd27ba3f72130c13b03d20b243d5830c82df067c25481a082770a94081c40f020604ec0b7821d801a08720b7c103001a07a408187570276103c0b781918d32142c6178cfb25ee14ec1ae83ec82df3f7c86e82c927ca435a09dc10302761824207800d0a1230bc34c83c722de1d5c25992f710621a9432c816e8277040c30483c70d320edc09d845b055614a413092ca8277040c0f486990eea216c30483c70d320edc1cf9050820707a40c883f702061834348876f0a123f7411584570eea4f94435857882070fdc0f4813b0616040c1ba854920ca196e1158d530f22209c0b290f913a645422adc76d22fe4f942ad82bd02ca4542185c13b07ee07a408183750a921ddc4178d530f56)) (q (ReplayFast.packedGroup 6 0x29c09a844d050222c409b8139050222c43d582cc827308741fb8642826f04dc0d18622826f0a044588e3f0d7a414a053c135078e480409a843b089a0a044588139026e3f6c05393d5044a190a09cc1350876113414088b10272103c7d982c327da07e471f8eb10d6e2c347844139826a113409bc40f078e00143068ac509c6144c24c8857027205dc09b864908f9113609a887b08991af600587aa8a0b102c0ce444d826a0a0422687df17660b243ba87f30f9e141413c90a8889b04d45d883c724020a0413582c90eea1f3c81e85051e5e508c8544135889a04d484894292119113635e81352852113485b46bda176113609a89590d120ae435e8b73037e50a49d3844d1daa003c21787690fb2433c40190d2889b1a2415c86bd2852434ca1490a308e609a42264959826a252643890d092234eb4a4a8753051d10269d694950ea6244209ac1a3129204d42448408826b1a3c4a486170812459c5b982b90e46084410b86ab0dd617543a08134881310248484957972a231a4a6c3c30339231e3478958881325240d184090912437446382c527dd231e86e90bb054a198a311d04b09131a245b982b90e46053435584d927ae1222204c949129a102414d82b9055e42ec3118957054a06fc0ce877517f207e43f088c68c471a3c10c93ed057a188c86b89598c0e370a311c7390c46429c1348f4088131a3c30b81a3033e068491e81bf042e255c391814d0d56136424485d50e82258c38a854906360eec1c084091096089c94291792172496c7ee4957854a3b6437987691006435a4a6c949129a1a3c30b81a3033e068410b904b20821c8c0a686ab09b212242ea874112c61c542a4831b07760e0492d884b1f61253615c904a9293423486882b90d12411c4a4894c92a73d0c46f8fe0929b434c35e90b692973cfc46f8fdc9293459c0fc8b73037e02f479e894904d2428a4a4d1670e7245a4867821f128b20d41a6935a9287003c3bb46c18e7e1a3c1a6866d119611e42dc86c08b2f3d2473490e50b2e3b8a1aec35d103e1ebc7334881849a05fc04a46bd858a355c277835d0996220435e47038c3a1d1438183c30c71250600593a08e73114c09d881d105a1ce41f146f3801e4e82311c4590276119c40e86f2889b188c2b89379008e4d4c93d847f0b82176c0a08155089924fe1ea88bc92770894272845720c90b367308f431db6001c16694749273083c2058341126b05d42c14929a8ee0672493c27d03a9243e34b890e923f06ac0d482bd043e0e4248ecf4506423c5a48dc21f11bd2446147817f1095241e2a8841690cb0c84a0c462184661884022886503ee24161008337051d23f60d0819f03f206fc05e4755839a1d521f7c04907dd1fee00387fa876b17b41da48c18c2e500a459c03f1bbd1bee02386fa9163103c13542718d1222c201dc03b04e11e9e2ed87a68f2708943bb85d3269e20bc459464d88ae089437b8d590eea13ec3c9886b02da193245ec3c107b2075a455c22526d52266008887e8d5311543544629a67a028431448938d2245ea335c4550d3219aa445c5df0a39220e33b8657242515de27987690aee1dc2261cf4509863cba43fc4550cb10dee8bf837a81f71cfc07d48778e461c3a436c4f109de3f42048c3cb0b9a0242386c4550e19216e93c91ad06364fc2427c689079215c49a9884503261b4a2bec459045215f463148458792182c30f86049067116499e44678ed2454c3bb886d103e116411486f708ce2b4c326816d010120c6307867090470fec7314811992a09aa34fc5490d3d17ce34585f328b919d691086748123064c04840fb8c2e03ea400c5e10a7e1b723fdc0a101c11fc6311857126f2011ca1c81448fbf2ecc13547d182e604fa3e0c60b1b3d173e30e86650b9e2112136c26d03691eee5e2863c8acf132c0a6887681f71c9c07d446d829a136426d84270ace11b23dbc3fb22050396072858910011dbe99c876e8f530d0c1aa87a88f6b16cc0ed40f3821a03ca3c8c58b0ae51e0e05793368eff09ec5f34671879219c2191c32327a51dce1fd8e508d5f0adc357467f878618ea2bdc14711160502252c19302a10dbe308836f04fa1292280d2230cfd0416308857b0a020b44082476f8b6615ca3a8c551164d163e2c785728dab14f436a4739879e43c2224c42f08911c96578883316611c369168709a5922cc237dc56d0df51c061e58d028de70f541f146a98ff6320a352c5e50bba15ca340c4531085054604881508cd719ac44c881f0f7513f634584d109f9131e216844f08490e562b684c7099214cc28e85b9072917ce2f984c88cfb116457846718c32149a331c777103e13bc68383d318ed0d6602393790ae20d6232dc4530cb3440c1e78bec811b0c84046462d899a12aa253c4a70371171e15e85c68a1b208c57c43b589460ed43b140e78a1a039a1bdc7dd10520dea314d18900fd139600384e488db010c23693ae81eb0b0c99684f101e9189e22c910288cf116499444278c32010c2368467084d17c67c98f97029a3e3a04fc44f013e1d8a2e4c5c9035911be9a190be86f7354c22b8229285e4f12135c37b04d60f1c002846f23b600fc75b8f17001e1602237c26b078e0014022902e86f709aca45900684d709ac1e38005007e476c1bd846f1e5e3b1c00784fb22ba42a485585058876428a27dc7732845) (ReplayFast.packedGroup 6 0x42ea0abc7531222011408b800506a618040f04121808242da08dc0a502ae13da020c09f117e010206fc201033a09bc0f7404180820034154820e8083037c04f93ad00821d4c685860106150106053809f01be010433d81a30236459c5b982b902de0c5c9cc86031a15046e04f837501bf037c3a9809f275a046c05388710c420484846887121a643548518737090104c619b804502aa0f44a4b41219766027a06fc09f10e204849cf819f034206fc0fc80df1c9e3ca409c8ec281bf04840cf809f10e24eb408d858f0476037c3108315047a038a06fc09f10e2067c0d08275008a029c0d1824107520c5c18a82572732037c0fb86030261090604f8871033e06fc0d0939f008a4eb4399848b03c20cdc1c5891f028e165c3e7854909de207441f83e507a612c211ec4cb20c6355c869423b841e048604f88710572425c04f887120c6027c15c887102360d74873411b813e046c09080411a1617f4300860312221d4c12081f303ee122c1be83810dae1b7c20488210a6e168a090c11b013e4eb448885b50d721d4c0228337047a0e2c1c68385028e048434384cf250a463436f41218476048455092850db108ee071823b06d20e8c36c423d808a08f40f046b9822e0b940ba81008c471a0c5e285e701f2463a2dac2b902361d4c04f8911275a21c4022858f03c2087c1c5838510962ec48569063212e3cf47ef845510b9163e35c809e8b0f0e440a3813f0e9a163a25ec5dd0b6216d21bac0410cf64342185c041077e07860fb890503e5046e0d180a7013e07840d082090236083e04f81a1041243420f0c2b91292027a0a9c3750785046e15c8b7322ce1a1c08d409f9762027a09ccb0d079e1fea072c7710eda0c8489887dd158d02f61fd8e3c813f039400680bd01ca459c04f8219216d046e0b78553062e4b0205ec0e522ce027c10c80bd20c6029c8b3821903f2428c25e90d4817b03948b3809f0432411a04fc13920be03945b981bf0272459c0fc820f017a046c0a9832103c21f843c68ed11e6e003c2178b6d2236016404f8fd2841f04e48204153814e42fc09cc11b041e03948b381f90346054c2a884bd06161d4c75b916703f2003c21785871352418c09c814906360f0c01f8179027d0c2e5b9916703f20ae40b7830b062a037c0a48eb70b0f10bc6ea9448897b154419081e113521f8441f83d7096d054e053906b01ca046c10780a702a609ac76e8b73037e459c0fc80bd014e003c5b69095074b1964122844f1e8a12547f1415381ca083c08d8b73037e459c0fc80bd0572029c0d1816f04c20ea41d88b6d06860e940a98edc874b38640ac8e2e86eb185434386070e961df4332849b05f6009c355420fa05e046c072820f16e606fc8b382750572068c16484cb01c60c540ea81171d5e003c5b68fb0859315448ff883b0b0e3aba107c0a7209d054e2178b73037e459c0fc80bd014e030c3d687ff0eea00048b4882f06360c7c18e87cf0f120884a2481ab00b615242a582bf029205141d2803f1935046e81e80e516e6459c0fc811b20b606fc05e832102a60dd443082bd1e5e3f2c0b9884a82a70b243ff411b814e42aa072c4bd2096046c154923d2186188c0b080a7055248f439581a1041e067c02580c311fa43a42a88f47006e0014a3c80e512be054c4764623855248f4856411ba176412c311811b097a434491e829b20ce1b362a88321050e451c3f9882d07ae241a08dd04b0c4612f40b080a7215a086491e92a722ca0a6c0df905d06420a1c3f687ef21f21f748af8f3310e650640459427057a42c48598fcf02362e4c1474623a09612f431186cd254e06fc91e829b043245940b080a720f2509c7f8887b0bd2029484e842d04f621cc1b5828f02060af47a8811b21dd1b3605390e88d7b055401c9445110d058615a82150341046e01b910b02fe0584300810102121cb408d86ad8a22172c31e4623814e42d225ed0bb214e3b640538943085e20bc48390de82b31ef401f81730fa205642b985b10ca21ed2236c8fd1e35047e1e384bc802b005409d40a7814e158c0538757023d04d62a480e6823f029c442811e818f135c063411f88da068c0538695026a0f2c549811f0b5d11b609a862308da029c0d1869507962a4c08f90668c53239478b446d8346029c34a83cb1526047c6d284e70d5a1af4162862908d91af60d1811f21b91ab605383cb1526068c34a811f214d18a61128b7e8c47029c09a81a30d2a0f2c549904b023f135c3e282b90d5a154c08f8b3a826b029c02481350c4621248464623814e16be0249090889b429c39c90d6826b04d4053869500920f2c0d18da50ade2144273844d0c2e466c30990d70d9a1c7418d85af08db361c7a0444d814e214409a90e30e7242b209ac0a7208e212482540a7826a029c19e911c814f04d405390632852419a09ac90f026a029c831843b0346122483343f98016160478e4135921e04d21fbc28f068204de0bc8582826b029c82c813507ee029c0d1902f0e72419409b906687ef029c09a83f907ed04de09b848887f3419c236905a87ef029c09c902e859b13bc78f4139a0ce04e478b421d88b218a209cc2b911f904de39f868f0c2e459c15c872304221aac38a86eb068104d683180a7826a1134053887107f20a0445883c70346434415c939102de1dec3b040a7826a21ec09a83c72402))) (q (q (ReplayFast.packedGroup 6 0x53e3bb884124d2133425a859f00021e7406888130eea22543f98321237a014c2a682870ffe1bfc16082bf07fa0ffc14f81fb1019039e7578083014e2ec402088e720821ddc41788410082039c266903d23fe413a073cf710af23da2053c0492069020e07380a70106158c722804111ce1dd43f98da509ce053c412867d1b0e382a0a7c56f0796397472f8e5b152649e49f58e6081cf029c041804111ce0fec6d4888e814f020c02088e7029e029c0738df71bf2381c9e08073058a38046ff80871c09039e71e8e4511ce250c417881f030210bc32d9449002e152473187750fe61f8419093c126d6492c8a482bd043e039c0cb80871cc1065e70888df1c51039e71580e71cdd06063ba87f31cae0c848ae91bd2496174c70582bd12363892053c14f0106010405381811d6e0fec4738777111e20bc2738ec70cb622f476c868b099213142a484d1082e3b5c0cb80871dba078476d419791ce3b9473d8321032e492c9dc41819d5e029e0f6814f0106010405383fb11ce250c447882f1026139c0c0905a814f010447383fb1286223c417881309ce060405380532155029e02080a71f1507b60a7808300820fec4738777111e20bc40984e7207a060621794490c8a0f720a7c181029e020c722804111ce15b402387750fe607b437d85f31ce639c416291bc83db186430f8e6b00e639920c0ce3d029f020c02088e707f60484447844f09ce49b2098c619019717ac0f6408381963964065813101062ec46fe80411c3e1334473894318ee210440992690a92053c0c083dd07c22fac7284181885a10bc42d8e54829f394c2d3823a8197020c0658ed10082239c1fd814f1286204c0c7818107b9063e217909e8303132c85b814d2175053e42981208197010447380830262032c1fd88e7029e13340c08be902422104409926907ba152421684111d92216c766418187f613348a584e90dea250c3b881211082204c3cf926907ba03442a4842d082200ac6c7885b1b31053e74783fb128604844478841105e204c0a784b707ba152421684111f0e216c7c4414f895e0f5c20b85671f0d03d62c08f16819701040658e8f07f6250c09088411026113c0a784cb01ea12da0a7c6f50be104c682080831c7a010475783fb1a4a239c098814f07f613348a584e90dea239c5f481211082204c93483dd08223474015414f9ed23db4217852d0eee204c1ee41319ed6032e26680ca81eb0f742a4842d0845032e1fd935326f2113c216933d06a20f72041c08320be020c098804111ce03d40658e5880a70c84029842081973b441fd894303ee204c85f80538eea1fcca408787064246f42e987ff034a008c07080cb00a60f72053c3fb1286225c0fe4083829e04c4041804111ce3ddc26680a7041e250c420818124d239242a88e42830313341fd894302422104409926907ba104482d40a7899a01044738e4507f6029c42f804311fa25041fc846d08e63c7a053c0a71d6d053e0988bb10082239c0a7818f099a06046fd87fd1c0d060626689430eea4cbc63b88130fe6139c0c08e57085e08ee32c822187c20f720c0d15d0ffa46f470581811c49063e70e8e210b3237ca0a7c04111ce063c266814f1dba239c3fe8ec6829f0fec266914b09da13a44a1814f0ee204844208813112e0a7c14e879f24d20f74068842f086208ec6d1802a831f01040c78e8b1d2a1ff42a8877707ae4b720c7c3fb0082250c090888f105e204c44b81fd1f16330465e842f08a2105c0c783dc83fb1da43c387750fe60c848de86ff0842174c3ff82c1057e08840d281fd0542008c3fb92a884771dd43f98321237a15342e986ff0582505a053c4cd12865074053413182624102115d10721f2172499e41319d5e01047b584cd176208ac72081311c7108ae02088e707f61ddc40983dd085e40f2053c77710260fec09084c707b9020e04180a720be0a6c02088e703ef108419090be81eb01047c640a7810601044738bb101ea029c26681f7041f3acc3fe8ebe83ef055c3318003007e16043798f191e3a3c7c94e8f1a814f239c70d8e871ee60fec2178aef1ef20f047ab82b70562029c77840f58536010447380f5029e10841908edc829f053c4058421000600fc19085810de63d447a58f53253a3d3a07ac29b0082239c07a4157899a0a6c4a1877110821e7c93480d50a9205242958144829f13344a18771084221043cf831b0d3e49a207ac42106423e5a041c083205e010405e904b056e0ac405390411ed603d47d841318aa21fe2053c03f02e648e4900834306fe053c1d591e10129020e5d89041209e3c1c354903c808301043ab80410106031c83340838106083c053891102624e7a053c083041e055c053804103ee08ac9e581bf1fbe0a945b6422b9fce3b8411593a483ef4eb4a1481d903ed055e9d68156841f01046c880410092083c0639090841f010410780c71fbe0a949ea420f8082031c041820f176201046c3823a847b067489085a5005908ee49481bf1e82429c76c842f06d508ae0078774841f0104100c0c7209507de26b82b90dcd07be1e58892810701046c3808283c30b149e040838346010411589490105048600587b68107068c020822b20ce01045d880492096424402080a721a23d0422690df010e020c86e40c787961b8c8f480c6813f1da41cf84208083010404f81212852) (ReplayFast.packedGroup 6 0x1040fe8ebf1d0e3ad40298eb283fb055c3bb882f20be416c2bc906a83df003c0088e92834b003c0088e8882af007c4088157008206940eec00f00223a120c0c723030205320d2cbb102ae411c0d28d8702ae412c3459035207a1c3478341a582ae3abc0ab904b008240d48208f6b207a133421782c90ff2355c3ec904f0a92413443b904882af007c40881a502ae01040ee81ef0b0207f20eec04103de010404187770636210476a8ed91d1e07fc76841a583ba055c007877122621dd43e782790eda1f744a1881f27aa1bcc2c0808327b60a1415e81a5048a083c10f894a834b06fc0d282650339083e3b482451006087c4a941ffa79e49a20eecec103ba055a0fdc05523590776379908f001e18740209091211a1a243d58723029a0704849415783f6055c02081dd26c21dc43ba81ff22621f3c09d93db22923b9477380871dd907fe0208e9527aa1dc45fc880b1d461e7c15e88f31dd9077619081dd03fb361c73c41fb82ae003c37981f781ca1dc43ba91310f9e09e40e7d0db21aa021c87041578082055c0e781ef80223a3a0e7c0e51db9055e00786f3039e055c0f6c0e521bd079e21781da82af055c0f0c0e521b5055e0ab87ab01ca42ac23990e082af4f54020842f0b02076c4a1882f120e0e947a28f97037e00fc0ab819e83b742540738f7e839f073c85d90b90f5642f4239909e839f16049ea90850eea19643f0844f217e3cdc7e9849526d507060f78180835b1dd43f08777112e0c842a885c31085065e38e839d0285063e021842a8303181c387873f0b121be436a84de81070604210401f803e39140c7801f0106393471e8197109a01044738e6109f650ec707419780920f1c02088e71cbe394472d8af70f260534391861710b2397470780550c7a073c6ac82111602389c93a8762831f2ec4041801f1c9a37f402480411cb2398c7288e1f029f10bc073c4cd01a71b24483401f81a640bc069801f010640d45d88eaf0082239c07387ab2099039e024860d087640fc8218f6d0d6e13343bb8c771026053c5f540d3803e020c02088e701a64164073884d00361dd43f0906720ca063c83140e781a63adc041801f01a6416402088e70eee20bc073906720b624ec831842f28923c5c21d8bed0a92113c0ed837681cf2bdc83340d3803e010447380d301ce213400d87750f9e0ef43ba87e121b2434c86e818f844e45042e981f9063609c2073c04111ce039c020877710821dd43f087cf0a76063c0cb843b1dae07dc76d41979d923a4476f9269044e19346ac854903c639ec61c8e9e831f01041e38af715264d6477484b509f6139c40b8e7c81cf010447380e7032e1dd43f987cf078e01040e0818f0bf217ec0f082c509f6202c0459149035a0a6c0df831b044e066c2bb90cf1e7e085c91c8fdc83c342a486990dd0f2648047a1418f83821dd43e78041077a1ddc409882f10820f1c0c78859215e3e6c6ec8dd721ca10bca2484cd1ab22fb41ee854b031a12d20e0c3c70c1a4a848518777105e0104217944917da153c2a5844f158a1bcc3bb88131f32373c6e88fe5099a0b0c925938316da2ffc27583dd063e0c7414e81c107fa20320cbc04111ce0f1c57b8a930c121dd43e78041077a063e3bb881321663e842178bed099a31dc0a7c44f07d60f72073c0490082239c3ba87770f9e20bc073818f029e183485c81f72179053e02483c7029e065c16281ad044e430442c90c6832f01241e390c510b243320a7c049078e4a8485090c1082a35641f940e780922bdc85d40d381063b0400f80830082239c069804111ce039c0a78777108242448468f7f211e49a41138549032d053e02088e707922a4c3d5909281cf158c84240d380821ddc41780e7095a053c7be8f81289215240698f82829f1ddc42080e724d215242568041029d065e0f39278829f424484680d381a60532073c777105e1dd43f9804101ce053c83e842f17da361c39b414f8d2a0f2c30e8a93212241f4846909328921c8c362914881cf1ddc417907b210e4224a24814d0a92034e42d8055916e1efa00fc08301ce007c75b8ec117620104747804111ce034c76e80490642457402a8e751d96089c9b987c915923a6c15e88dd1d9d034e02483c70c12034c76984cd1dca31dc30a84e71dd6149c40b8eed09f639fa069c0491d8e015619093c108421ffc2e982c1057e0a7c12d81ff236e23c4029c4cd0ff9007e07380830082239c5d8801f20b201240208777105e014c7ba8f7b0af23dca029d06b0092417c26687fd20b5007e02088e7032e007c3bb882f0082014c02a8f9f1f16089c6ac864d2892174c7ae88d51de90156020832103c207b2029c0411f2e1dd444a87f3064245740fe924b22920fd41e68890803f00043ce877710261dd43f087cf0092014c02a80d3099a007c11390da81a725048654055809207ec107405380021e743bb88130eea1f843e78053029e133463b84e7102e08ec00fc5d3035206b40ef828301a6035400f805507b908ee1128f44829f012485f40538eee204c024915d029e014c1fa83cd1e6d083e3ba87f30642053c2e99149044e43220fdc777102601241908053029e492c2e983f5044e138c7eb41f7844e311a0f6c7750fe6174c8a482271f3907863ba889500820c840fe924b0ba60fd411384e31eb5065e02088e701ca42520c0c8a90ffd)) (q (ReplayFast.packedGroup 6 0xb0c16294491f8a04d484941c5802a00d482c409f87864e1c14f4015838a005402084c1006a055c04f90a2838b00d482d80158442005401a887102ad0346001867a802b088443880d1038a10bc01a9065002a40ba0e2c03503e23ab2068c22110e203420e0c209029a08cc0fd40d1808200d40ff80d1099a071475b40d1808a00d400f941b0442185402080d10d121c8c0a681c127ae0adc14f83ab0295034601a8eb7085e034401a902f1b0e3c5c22a822506d630241c942338412121c2ac8543235908861108011099a3b540e2c42f038908860f790b700824d8c76a803502ae0f2c21787d90eea1f3c3f990cf008a501c13c90d283fb114c3848af083e7152426441c598ee1ddca0687d909de20bc4098beb002e07141ee41ef806a418a0c1c03502ad03460fe902c808b0a841198bb3008a08cc01a804103464e7c8a181670d4e0aec6e683550b2a02bc6794045a14e0b64110804103de08cc01a82df008a1ddc3b88841105e204c3cf81f3099a10bc93480d118ee0f7420a854b0a9e139c1fa8525090a113c868875907da0b0c1628d77030507ce1199089216e10bc3ac841505860b142278fd9158a4332022c041006a08cc16c82df04423b1476a82090c361d6415e82c3058a3a847748ac521fa1aec022843302ee22ec0f942dfa0c23aec83188e104120b7c3fc4221808207bc76c8777102642ec266842f18ee08845f5409f8412027a16fc7e30aa241e204fc89d279606fc04f42d9910a08ca14ac3cb221508ce119904a84eb020c2ba92a4835343e488383e30e2606a2119c233006a0104868923d254e086418782bb06be09d41458f93050e3d02149c8c91c310a2e01b934684eb48f401a8041254e1a9c0d18cf284af185c56f4233806a055c83341f18e723ae206fce4d000e3b0201ac1a3006a1a5c16f8ae301be0cf418b82090da207c48d4819d070a0c24137823304ad037e5d880de83570a3c33c867e81bf0b7c14a830b006a185c34b82c9242a0a7c15e83ab08ea152406f81ab254e086401c81bf26221a0c8d3842d04e906ae01a82df052a0c7c06f861706161a5c164829f05260eac90a82bd0082068c19582f10006181430981ef06624d7c145933681bf00d416f8617052a0c2c34b82c9053e11d42b4921507120e142c6831d006a0b7c14a831f0d2e037c30b830b05920a7c90a838908ea15241498385057a01040d1832b05b206fc0d587cf107e01049348f92863b086401c818d262211e433685fd23b50b660ce927d266d0a5616f8295254e00d490a82bd037e01044738b3c852b412c14a804111a600d434b831c852b412c14a82df254e06fc91e829b043200d402081a319e619e413d826f234e10b406f8617242a00e48e082bd029206ac3e787a1105a0b642b388e701aa3e1216cc415089e46343334295808200d416f9215057a1a5c14a88d305b20a4c1e1819d066306fc59e42d9806a0b7c16c9215057a068c020832b1012120c0ce81f90fce3d0216cc6970c0e1cfc16c82950786231c0ce91e50b9d0cae19f8be5247200fc17842958546147c14a431f86162f9416c829e862f0a9c94442f197ca485456a833f11720a8c1c382f085b30cd416c91a885bf00d457190d085270cd416b91a884871d046e341d9855651c422d868d052500d601a824303b20b7a149c5290d6a1cbc2f2839683b30aac34692c7292a0c2c0d0820527320a3c0ec833105261bc216fc243055600d434692c7034608ee0d0823b033d090e01a90d105be186c1049495061606841538c29053e188c198824303e10b7e8688035034623ea160c5ed02490a2e29786c280430f240104035976200d20ecc5e50a7a1cbc937403586a200340ec887b0069076685380df00823e4c86f814f1db100d606f8035214e0a84266801103b21ff484e41d9802213340d187770ffa1dd442090e9027612ac953923d043243b487782a317261a4c0ec81d4831b00dc057824d04e100d606f8041031a3e2402080df031a13048408ecd0cc6250ca4087752166207c856940d21f21f843498fcf0b8a00d495a828b05be3ccc16090b0831b01047c984cd00220c5c84e8eeb1bd237ac4a1842f0ff2204c1ee854b0cc6196463b940d03190c5e008805285830a8c160875f11bd0c2e151915684e305e404a40df81be42ea11dd399062e05ba0ecc2a7054608ec12040ff9b2a067a06fc0410d32364416481d901fe0cec022841f1a6a0cac06f828e83b31a6419f91050ade36942dd916b03b103fe07f800d0b5d076601f84fe81ff1a641648d9100920104185856d008e514449b916b028203fc0ec839481ff15b4a2892d70ab6187c023869900921c0407f845b04e24bdc4f1847f0849076634c82c90ab618640ec856d25ae0c7c22d82ab0d8e1aaa185c30b06a30034825430b801a0c2c853866b0e720f2c9008f4c86171a641e590d1076e0c2c853431f8ab61864868431d806a435a185c66b250e3d02164c2a706510b061088b92857f012476042a180823e4a14fc28f0786524a14ec37f04810a1e008858084eb06ac3e7882d082e429a138d46d25ad091639b83e684830a3c20594928477181c16c874b1b8d083e199829883fb055c02081fd03ff003c0088e8683fb055c0fe81ff02ae417c0ab8581041e198c1348f1e841f1dd409d815720ce11cc83241ff8b0209a478841fd82ae) (q (ReplayFast.packedGroup 6 0x60e9438efe83030f541ed885e82cf1824305900e82af21c4810414b8c0e182c813412d8c16406208fc60b020f0054812410388a60fec13340f58c0617f41d4838507160e3409d80971b8e1b7c37485a2813f0ee41378782811744b4452407389ba36b2034c129161e140c36d40458086109c2ab84288083417c82c8e4506323eea01ac963070649e200fd41b013d00565d88015003e01047c2401f806a01a4135801f01ea086402080c9002a01140399427285a239c08193ed023e0af434385451eaa16047774069803e03d491e829b034601040648015008a01a4039808b1f2e3e343668f6a811701cc02080150346011407a801f00d24a9c0df80c9020e04b4043811f01161f2c3ee8f971ed622ac779412d8082005407a801f01923dfc0208f6b0e723e4208fc041002a3e52083c29501eb03d4438801e81eb060c039c041002a00d47bb406f86720a7a00fc01500823e3a00ac01510f6007a015cfe306423ec200fc02b006a00541358871003d00ae015887b002900ae0f7806f001200ac00a803504d6011402081a302ae059c343811f00e60af45fc829b047501ce1e386870c1a2b142899407023e149c6de86df161e1984083406f802a00d41358e5a8057005401a826b03de396c00493d51fb5005600a80f50432052c081802b2152005407a802b019240f400a814b01ea0864022802b034601a49f682bd030248f415882b700de09040968073006e1fa4057817f262211041158096825b1a1c30a86070e961b5c36f86e90d461ab2037c015005603d40a581810346011403492a7247a0ac410c81d504de09ec13e803900de04b45f38073a1562194039412d8c2a181c33386650e922f9c23c406980d204b20c0d4271f95052e01a802b20b504ee1c2930681eb00ac851407380560a1c7984053a836102c9c382408057011400a8053034600ac039812d211901ce0158045002a014c0d1908d00d318743448723247a4a9c0e282b7056207440a58240805701cc022801500a64e240d1802b00d203d4823812d8c2e1c8c91e92a70432053c31c82b1124d03d602286892712010482084cd1aae411c0c0904c80d300ac00a805301ea01149c48069208d03d60158045002a014c9c490471b3e1874391814d043224bc31c84d10c9e0de44b1402b80e6014c00a802b027603d409681c0829f185c39192a7043224bc31c81d10d0504b607a8045008204b48678617029d03d607a80110f5616047a181db1e6d03d6022818d035201140c6941b03e2113c23180f5043e20d44a294930d0907c68948493047209342f1828e827701cc0298d87027607061438f3f00224e8209dc3cb152604ec00887aa82770a1c7a141218816524c128402b80e6005402986f5038207c400887770eea207c4208813027639746e08dbf21720fec0909301099a49a4274802b07b907c60e080450346071400887ab216e434c0edc4cd04e9071630e81c4838301140e081db00d3185c3918257254e0864034863883b7070400893a1219d070602281a30c3a07040e2c723247a4a9c10c8639056219e40ea41c187962a4c0d4c01102cf1eac8694073806a01cc82c414f8e46053410c863d0fca1efa039c01500a64e2401a902f006a01cc44c8f1680e7011400a8073006a04b40a7818d20c5053e01a9064825b114c11380f583521f6c41381df045a1052039c01500a64e2401a902f00e6010401a88e701e901ce00a814f0389014e00a81c100a60324846405380e60704029812d20760a1c795412d9e4e0c3481a4073802a01140d18073273e450c0b382b7025901ce0e08015006e014c02281db00e6506c0578d87211a48f415b824102f2025c04a876f06fe051a039c037034601cc846923d04f24a9a039c04103f6509c7e38fc91f5e239c03941db8382014c00a80451b0e076c0c6908c83b7011402081a3211a48f49538615056e0ac467983ab035610b481a81f103b6422a0fdd099206e010447380e4838300540e0856b03ef18048ed412d844207541df9497040e032413d88ef0bde057409681fa838307040a781f7209e41043548f0683ef070402980110449070600a81c11b0e07dc82780af006e0114a0d90410aa2411c91e8219056e1fa4120842d02f2025c04a844f043e104c0d4882684570d2c57c41f7802a0704057805303e2004432c93d5089e1d8c7f1418da83648f415b818d048107c600880e4838307dc02981c103e2002411583fb03ae3c1a115c1f1001208962c080e51e8907c60f88e411c121aa471d41f1802208920e0c1f700a600541158009038208cc82790410aa207c493441c181ca1da43ba93a503823f8a13cccf304de1dfa115c011045507de0298015052a004413c83fb03ae07dc78342799c7a0f2c32d80e50b021eac1494233a08e509c7d841f7802225040fb422b9c7a08960728e62844352548a182070b2507ee98c809a80a7005402980350192418a0f8c8390383441c11585c72601014e0e08011006a41ac029905e838300d40e08014838b004401a81a320c61dc491e92a704321e7c14d8cf311de052406a84cd20bd07068178011006a16041e5804b0c51053e6c88014826b115440f882f10d24b2420c4015802a41f40e28045006a010409a814f0382055a0a7c015211904d60e28041002a06947608183211a425409a814f210904d63bb8759105e) (ReplayFast.packedGroup 6 0x18042b580150c0617f410f825311421cfc120871502760b9436f84e71b8e1a8c80c81a103f212e441d87dd03be3ff20f5c38903d6042408e87c283d70e3c1c4810083a30f2c1098603078e000c2fe857b02121b7c7d4812505fa0742055c3cb078e146c17e88c5124a097c055837303d61e6213cc155078e0f2413c85b304fa02ec5e1427d878e000c03680950f71024e1e3800307920e2c21f80930b824abc2ec847884a30f1c1e48259015e000c04a85c108ee17b424c8be70e9d027e1098003015e44a404b838b04a21d8c04f42798006510a137c0af078e000c1e49129012a170423b849711ad09b623d9010849f0fa480b423b8476402c22b90108477116422a9016838b0f2c1e381c484730f2c1e38003012e04242dc85148173084c1298239049e4abc05c826f11c508e61e58603078e000c2fe83850e960e2c09d86df028e14dc942423786be0a2a117c003070a0e1c04a422187960f1c1e482590eca244a109c5fd157504561808b8b022a0e6c3d84209888e0b548fb828e83470734030844705b64b8c1098298831b478c87b83ee82632cec4de92d0804f068c013818d02623d020d1cbb1078e476c0d141efa5f61844909847d0bba1c848f141a3831a3d049a181a2804f009c79340d18412186c143822e804f0f7c013827d1e6e3d040f7860f0ce203440c68027007a08dc0068f1681a303449e641ef90e20f7c013827d031a3d040f7878128024fcc47382211e763c540728f0484430f7c11b82cd04f107be013818d07be09f411081ef0476186411c86430eee09b40728f53008e16aa136c6631e1908e6013818d07be09f411081ef1e7639dc78282391c1908ee32182371e7239dc70681031e5908de11b8f3501ca3c0a11bc2371c3203347a7423781ca1a047854221801a3d020f7c3df004e09f411d418d9e82009c0e6948b15762dec1d79137003e343c67192a716e64f2c2fc860f053607e4108818d0382053c0d481b5043e0e2c0f78221046e08ee7908f1b1e2a3c7c3e68bb11e2508de11b8f0b1e1e3c1478687cd17623c0a11bc91d05e508867888f010c4a3caa0f7c0cb09aa1e6c0a185491e7e3c9c79784530fa63c1a081c42f02050216042887483ab1844149844b0b7217748f141a38c8607ba0b8c3a10a41054e0e586170c560f0c2bf4085816a0e1412a82110339009e7a08171004e182c55d86150b9a021414d82b70556087431581a31c1e3bcc7a18f371e2e3bdc086815283470bfc594415389e6099a042c1710346054c2e68027010a182c55d8f271c1e3bcc7a18f37099a13bc13641538396054c0d041a382e2072c12483c3034205c4124862b056e3d020b8c1710c16068c0db82372242067c14782b11e81068e0b881a2835b448428f828e834744840ce851f04220a3a0b8c60b049206e2013c0f90476182c30a81710c16092430a802711f21992013c08503460664110860b1576086432182090492075433b82fb004e0a5424183890efa113c14f82a11e4a3c447958f23035a3c02150c64325d2440a14fc02108d61a6c35884d909b60ab214ac2490c1606f2110c2490c160b8c0de41a3a2ce3d0207cd1970786068c0ce408590f62e7400d8615233a01241e381d50c162aec04280b51b164d34230921308e2197c332822101f222dc2808d4f23c61b2c28c82db043a1a6c15b93e684432aec9098049042e0f0c0cc81a905f603f416a873d0d361ac4911840d07dd03e6042860b0c2a07546c5919d1576118490984710c7a03e496886cb0c2a18f48ce8049078e08840d08519247e1a842f2872c81f302146c584610c2a46740ea860b157610342f281a10d4203e20f7c04909863cda042c60b157618540f78085110618ea042c01b0526195c0424293893e2f82143c1cb2482066a0f7c2490c1617dc11641d582a23cdc0ea93431e8107560ea8f270c162aec1438f4283ab1854305920d23421cfc00182ff03aa2e74116924107860a3c0ce82b703de1b02143ce0f07f6341c7a0881b029a451442a427d9e4e0a1c79b8f4304fa13bc7a0814f1c1e09b694887ae829f1a24391814f003e07345bd91eb07560b3c0c6826c84fb132c13e42878c2e483430791a11576101c12c92e90e6e24c213ec14d1e8109ee01a801e8263031c47380151dfe1a2c02483cb015a04c47078f270ed2441c02483fb0e6e0f8a13cc769220e09147958f1101ca3c0213ac4f5058e0c8a0ecc68b08b60aac19482dd05aa07643aa86be84cf0b1c3d1423f888e07345bd83af0552070211cc00701c908ce0b086bc82a308cc0a883cb03263cf20a8c23f0472054479e423f9e7a21247a0423b96e63d0211cc7c10467005477f422d833e068410b862a8457132c0a68f66844f17f447a4225875a08740d1912084430874056821710c508765ce83ad051e0b4430583ad0c5606ea0fdc341051e0b840ba8101027e042429c812901ae06820f8c30728d507be0e5895683b72f7c2fa850483ab08fc30591d31ad1071627081c483a3249446d80eb1205071628d8f6705fa25420e0d33724660b043ea41a98a3e0b841e141a38c560f0c5d7418d8bae084a0b3c2290439043e0b3810f1f49059e0878b3108a63eaa0a5d399034104b60c08662823f0054096811f0c0e182c0a585fb099613347b182b916e6154c267840103a61bc20a5c12d02ce052c0c0883d0955))))) (q (q (q (ReplayFast.packedGroup 6 0x186c34e8029060e1bba01dc09302aa046404b832d051e080c1cc80a511de07dc01d40978232024c0aa80390fa2165414793230605024e19b893480e701e40128d9102aa00e42c187d102ea26fc14785e70bda0464159807280fb029425185e880f3055401c806d04ee17a203bc31b028a051c0a4816500320a0c0794075899a0352033cd871dfd009601291da80c700e40aa82a9033e1b740d0831508160ccc25f8290805f442c012c04b002617f41e48601078e0f2c10980150ad600941d482f503a647cc31b91592836455c9a4802d03f2018c03384e11ece0c1c189862f1dfe23a448a892311b224f44848955031616141b9825d0eb614c40e181150fae43d40628d6d0ece044c1a487ff01d1009600a83cb04260f1c30083c90bfa00bc04f80930a360bf403a8eff004a48941c5807704b217040904077878e18041e485fd128e19b411d4025802a0f2c10980751dfe0f1c017809305fa146c04f8fa90006240c03b894700fa01e448b88c5052a0e1449280eb11b600940ce8063027d01de0178075078e000c1e488cb00ee11e491380bb092e511c3a74077878e0f2403a8259079600bc049851b0426005417e89031dfe027c1d58fa9000618042fe85df0b6616fc0a3829506fa245c332892500ee03ac46288db004a0a8203ac09f000601d4126838b06fe025c2d083c7005e0f2c109801501260bf428d8fa9015e027c117892500ea0e2c48180eb11b6093404b83c908ee17b424b88d7024901d6057809f045e01d41e3802f0796084c00a809305fa146c02580132252245c055864104de0942049c09f0006024c0578271012602bc04f802f000603d2049c02f0c0215ac04982950171024e1e5809f00060f240498741071e0e0c1c485868127084c00a809f01da0f24300856b1dfe00bc7d483c7012608ec110940d04d9024e0498601078e0f242fe866d0cca126c23c8d2304f103b630180030c0217f4076874b0cda04742e085b90b661b3c36f40ed9dfe0f1c1e4810e812700541098eff013e00bc7d483c70792024c076811d0e96043e12c810e823b3bfc1e38601079217f408e825902431c7c23c411d878e18041e485fd0cda043e11d891281db0f2c1e380030bba1d3409288d1021e04741c388f701da245c9428146823b0f2c30183c70bfa0d9c1c8410f87020df447b80eb1219024e1e483c70796084c00a86010ad600bc7d48eff01d2027c30185fd0452024c1be83830dae1b7c29b8517069e08ec110824f04da12a44664093802a084c300856b005e3ea404f80930e9a05f400a8eff07920f1c1e580e904523bfc1e380030c020f242fe81470a9216cc336810e8127084c0178093023a18042b583cb00060f240ae81470a9215cc12f828a823b0f2c30183c70bfa2e341b34093813e00bc1e58603078e000c2fe84bf0125043e11d822104da12a408740e99ff63fdc7fc8f5f0022233204fc02f002a0f2c1098603078e000c2fe805308160904162809f03420ad41af82a7038a0ba4049c367027d00be300856b002a0f2c1098003002603a4049802f00a614142058241058a027c0d08345056a22841af86ed09c23d9c0358915125a242c4aa802506da096c18288d8805f05d404983cb078e07ac08e802f002a0f2c1098093024218042b58603078e000c2fe813b021216741a3819d0a2a018c370413b87923bfc1d380e9078e18042fe82d70b360df4336823b044209f448988ff129e24ac136812d02da3ffa08ec02f0176024c09083ab002a0f1c1e488cb245611e432885b30b7e0742017c0150426024c0908eff078e000c30083c90bfa00bc084838507120df408e82590cca126c2d08478823b0f1c30083c90bfa19b409d402f812608dc08e8535005d08de91580150796084c77f83c7000618041e485fd0a2a16c40a38295069e04ee11d8913118601dc47f4121815e05fc1178109047214e40804093800604ec05780931102027e2058241046e0682049c13b015e000c04b8093012a09440bf825281270f241e3813b012e4ce422780af0c0215ac00a8213043e024c04f822f06fe04241a584970fd21ef40fc8549202a1f4c7fe409f8c0215ac1098120812f02bc300856b000644a404b809f0716094e0b0824082770f1c1e4813b04b2084c300856b04a6005414e8efe827704ec1e5860300060f242fe82c1059a014c2058241058a06841af82c3097a1e4403842cd8c060f1c30083c90bfa0b943a586df0cda19941a7889e858b102c879824085870b0400182c3081609040d0835f02890b0e172874b02ea0e42160c13b042618042b58603000617f4450829504820e341c582e50dbe144414f814685434a9c342429f8796000c1e4857302ba04fa09dc6030c020a7c39f82a1052a04ec38e42a1853e1cfc1e38601079217f412f834d0cda1924387847906b60d3c4518240853f00541098eff0c0215ac1e383c904b2094c14ec23b12260be47fe42958c0215ac10988a1053904ee2a486010ad6084c09d828b04be22841c5824085170f2400a8eff078e0964129823b122608841278419166220ac8a283db096d04ee2a483c9042618042b580151dfe0f1c09d825f04b208ec4898221049e123459884e7002219447af82291ec909f61e383c91fea400c8008455201208a4489425f878e18041e485fd0e7e0d3433685b308f104ee2a483cb0426) (ReplayFast.packedGroup 6 0x47c04fd28704a902160e4819c80df0ebc216806f004e00f43b68829002e429a037c3af00c64654036861700fa0a3c39380790c721c6c38b87bd178a1a3c04f406380da009401c8219254e48f41d780a322ca07241a0806305760e9c0ad930502a61f445e2913305da1a3c07d4063a54e072410c8617015500d680a803500c6409413d902500c649e418d802511ce4ef42104063a04a00942b7822b0abe152402f8689029a1c8c37c84df0a7a14fc355829b00c63d84008806f1f4e19cc0c38efe80df15545988e3308aa1f9477f4063804a15bc1158549096e20ec4148417085a08648d6403580c63a9c80a805f00de40943448723015e00d410b83c305621aac2ea819e80df10bc6d2825709ce300c0c140639d4e018c80a85490ade08aca24882b228a12dc80c4063a02a018c77f8ea7010a02940b4875300de49e481240a580be1ddc417842f002d021680a80631dfe3a9c007805f08aa152459840639d4e405402f83df0c2e00fc03184ad085e4094344814d0e4602bc5b982b9042e1aac2ea833902f200d409f87150a9203643a08389163e040417e406f865e01ba031d01910a2409202fc617014a0f1c45680a500be0f1c04280a500be018c244902480c7029430480bb009203440a680d7015e015410888c100c61a0a06bd3530ae21b4a068c0a500be409205dc87b0149021642c902480bf02ec1e391db2916185c149849700be0ecc10b8727065e18e45e28653003634e438b405f88760f1c8ed80d729160a4c30880d122e20374023857100be006c2ae8465028a02140c2810503920d0206ec293092e18441e388b7081a0fbc8f1821d240219d206bd48b0526125c30883c7000a03e4023803f074e22dc0ea840d043a0fba05dc3c70c22466ca4593430176009400280f9007e018401381bf01ae07e472f81391db1035ea4591a703420dbc14d82491b160af401e8bf881770f1c308919b268601b430b850b01760a1c31e91a70e4e2e84383870502860dbc04981aa81774de402482170c2210eca459343017606342f680d7057a3e4c02490bb1cbe3f7c6ed90dc81af484c1e388751b1618ac60092011ac607ba05dc217291618440d48875039605c2052d00f01760294848884f00750296052884f212102ee01280bb0c2e03e41d383ab067203a407581a101aa03d406b8695220a1f0424e819681af03e419c80e9232e0eac1d380d50dda06841d7840720fa011c2d481fb028a05f428d80d701ba151c21440eb81f20ce407480bb01e603d419c861701d61c6a07ac57120f903ce07c833901d217ec07580ed0ae2429a076c3390e2e0e241c681bc81d718d49bc90a681d3465c07c86170d12053439182b909b203a205dc617081e02ec8488689029a1c8c01d80f9232e0ae426c833901d31aac0c487148077185c3448723029a0244108821900aa23045ef83c3068200d438a855f0e821d1401d812e81ab183c07e81bb0396032431540bb881e0296052804b0176459c84840c98d1e183c1718242818b1c9c05fc0790e3502c630b80790e2e18f431c80b1028a1d0c45b84a1051e057c15640bb817202bc84840b987961f0425240b18756185c31e863900f22f143a28716815f05348d6916700a902960528ec10c2e4a9c8b281c906824244055c6890e46076c25d87150e8a2f12052cec1014701b401291ad0c2e48f431e91650e4e0aea04fc60b0e061d1432a8be28137465c1a04097800e44e2049c3a7070e0e8203ec03f048e09c203cc63d0c72128469c406d97ca2b5490a830700da46ac039c3c30c560672036cae3020d018e2f3803b8bda137a014c48f035900960aa8039004a01b40a081790052102c15791f30db900a6036888702aa009401c814102f200a4017806302e61ea41978d910bd223bc8b3803b051e0abc45a406d804a0054014806300da15a42db85b30b0601cc8b38161068622cc812407380da16dc2c185b30b6215a4012802f002a00a40318155007208541a183a9097e22cc57c807d232101b6012802f002a055404985e9042a01b42f285891b5a1784093831105724804039840b0a824092036c0930bd2009403680b100f21e046c88573055a20041578341026e102a049c02500da02c43c0802f1b22162c111857302c245941fb406d80f21e040aa8039238201b410c88ce80f300940178d9102aa00e42f385ed016601b41da8497024e01e426e86dd23262dca03ec2b9204901e60aa91c1004a00e4157840b02f20f4404d4025805236440318155007201f401291c100da085435e80790b16177c21b857280f300e40aa802500da00a4031807d2382085435e858b04321e0422140258f0201e403e8063005208cc2c584a308864a9c01293fc80f301f40148d9100c617a403c82150d7a009405f85e70bbe1e042b9407d804a055401c807d012617942f689bf012e06142b8844304324a9c25980a4812701f40498097812e24e408d409782320abc36e40939b22055401c8127030a162426e82b916e61b7418a919080fb36440aa80390bb617742b4814102ee1704093935309ba50043d3402980521e040aa8207019217a403e8025088600ee2f28591024d00a6049802906e200ea014c093004a1e046c88155007236b436e80290406082c106828f060e0acc377931726161372014c6dd1b5a00943c080a50bd201f42c884430146)) (q (ReplayFast.packedGroup 6 0x206024909d00a6426a033c0f501020054033888501f638c401780c1005e3bfc49f90148183405477f8455110a1ddc40f8b890e4a3ffa033c8850102005480a8ea5001e1ddc417842f002e019a040c015204a405407d868b00a602040fe870d1c6e3bfc017902b1d520a342a480e504f640a2040c68b202a003c00880c105ee114c4738e83005e3bfc09a82290f2e1de49b581e3010200e4814831b02ca15bc0a340c18022003c06040fb8146041c029801500161a2c0fe902281ef13d413340f581ee3f2c07d8105007a03d408180e51c4e0fec44784e71af23f8a082c26901f6040c07a80150f023bfc7118e9702ce3eac087902481f703dc07d81051f963f7c087c0150d1621147d441059f9a00547d58269039a2dec1d7878121ae0ac415c81c081f703ec081c8851f6103ee00a8fa901f6040c07b8fca820707343c08e8116e6003c75040fb9b0e005477b925503f20ebc7d440f781ea03dc07d8103039a01840fe80f702062aec30581cd00c203ec07a870d1b0e3be2081c40f110a040c0828fb500a63eda082c10301f603dc20780e51fba014c3e08ff0820703d40668e2681f7003c1e591db1d3903de00a8fa881eb01247e240f380720dea077c885040103b6190907d211e03bc86e4033957607342fd803281d722147fe40e9875a076a05cc0530d1602e4074821d0f820ec415b826304fe052a074c0b901af005481040b989aa1a2c02980e909fa0ab430a86770172086441b40b980a613f4029800d018e1734014868b017203a426a80d7055903a62838565099102e600a80a3010a22141d483b128360d0c91c80b91dfd035e33b85df002a17341e58029001a4a74814861509aa031c029888501ae03a415e91b1070a19a4222863b1ffa401c0fc913481d3014c00680c707964a742e6868b076e035c0ba80150146021494381091dfe139c9e88c0281af00540518049003e0bac09486ef1dfe02e48074053801a035c02985cd0c161f0406ed06301b32aec01e80e521a9014e00a900701b2035c06e80150796014c81480e900224f048108fa9253a0b1c81340e9802a031c7b14053818e00543458049079636942b7861d152644146cf84d10a3a1d0c38e833901d2003c473801100a63a0a074cda509ce48b4943815081bb005404280490b9a423206bc015110a035a06cc3270145035e7fe88850b9a411a06ac4550e49034616a8298819f175c1dd4003819e055c4a48bdf28c208141478003242d033e0ce81f5242d000e30080030a820f12064c2d5036103162f6818c800f3b540038e6681833aa40128f64817f117c06040bb899a217a05cce3507f64f441e040b7834608fa034c069024502c60128158815f0ea406440938752024a055c3c7287902a601f87d0814b506c2d640a3802a4052032c02900c900ce024803281370034812406380c608b2048d4110459022e0249058810b0124807407d8092423203dc199037606cc0dc406d87ea042c0544063a822009a00ec01d1af9017e114845724aa022c999807e80772f7c8684035a0e63aec82e81031c8d00a600a802907be017c0314029807601b40148563002a00d48034029807600a4037c015201d00a600a803b00c600d49a9844f26f210d421c843d0ae20f2430b8029029a258c8ef821b2032132c26c865d0b7e4cc41ac847f02e63ea2031c03b00da401a01dc03b109e00a201dc06300520244057803b0422026c074402980da185c00a9025010a419c02f802900f6064c40380d50792072c10b8727065e01ba03dc015204a00a4036906700be0214a07904b0c2e01f40528f4100f6465c07c822517620b840ba90d7214e0424114845309ce192c3b583e70cde10b440c863b0fba07e4631407b802a01b4833805f204a00a4042807d014a3d0486e80630172028c05585490ae2429c22a8b3100f618ca055c015204a01b4042906700be00a403e8617028a011c05583b1042e1c9c037c06f0c7902ae0a18175043a18ac030819681470054812806d010a00a403e80630c2e2e84051871b0bf602ac076812b045a36c406740ab8e2e185c38d8063028e0e7410e83b1042e1c0c058865326a5028e5d086170ae2028c91a40a580c6185c3de803f02e615c43e8809f11722e84051c21700f1027e07c8227240101f6a07834106720cbc16881cb043a06d404f81ba805302940369067002a017c812808500c6503c825861701460af4055807d00520c6c20280b705120c240cd87ef03f2332a03ecfdf21ba13d400a90250a9215c48539119222e435c7a0860b08ba2c541258be319461c4403e40299fbe0054036906700be409404280a5014602ac86e84f5057a503c82580290bf602ec0b2838701ee0bb45f187a5050e087c3ee82648177483c2d48f41214e300c1ec922c805302ac30b871d0e360e2439380288157018c30b819305c60b4c07e868f07920f0c1a080c4814b0054036906700be0f7c812808500c6185c05280ab0d1e035410b8727065e02fa055c6170a361a542b780b9220a465c07c84d3068214743a3871c814b0f242b1920d0a35028e05190a707924d4c20e937881473f7c00a9025010a028c052408584220212052c01500be40940318617014a231c30780c901aa06ec0a983c30e4e1eea052c01521ba0a9427a922d15e2114c9ab40a3802a3694812940f07520ee40e581b50376) (ReplayFast.packedGroup 6 0x1b416a852280334a9c91e81cb278d00260048f7f211a500484840098012004e00690908013006400480128033423403792a7039a3932009d059000e476c2fe80390026030c03780b917624234848923d0052076c14d85410126051c09f86a5053e16c40a4819500321cc47e4406d888e1744153806c8173000c81a40a7801208a49fc887909c9028e003908481370f0c95e4003802a000a04bc0970142005404d9006812f025c726812d1cc1025e00380151cb2001c04b90050143084c9004097813601f618581cd00fa068c89b9337011a08240da407f81424b4496983f5089e025c585807e8117219c01f9197051e023404984a6810f398472e8e510c3e0f242938e5e8107442c046822f03790196124806480fb0aa45bd407790ea06fc6c5821f09ca4c743fd404980521fc2015c02b1f7501165868eae8067069c8c8402d8aa2413a003c0070065003e01c81cb039218ac205815b17ad001e1e591db001e11741e591db008a01dc0168006808b0114024800f0f8201dc016888521aa03948284077801e1a2c42280b8808b003c3058699022225ac423800f0d32518c31882a3008a0196305862b262a0a3a029c5b308ed003e007802d00f9012e2be9351111101260169062801f003c01683cb23b63b52007c00f005a418c016803300ca0764868400f80a6003c01690d500963694273804880a700b44429047001e0392025c02d219d0126016867d1b0e3cf2019c015204200b6016801500664092005c03d001638c2016c00d005900ce01686990066011619980d0806700b434c82c9088e01ca016c02d00660124037402d910a01240199035005a00cc045402d809200a4019802d039a01146f3402d8796476c9008027009601240148033005a098c5d88de70396020c0d2808704c20894076404b80660124014804586424252019c077009600b444283cb0066028c0538053018218640218045209503064429049207a033471e40a780ee00cc44280c0814700cc03b804b110a03bc05380a30183173482540a3804e028c01640a7807a4f0c0ee40a384c600a444287750eee21ac8279049209a207c22c883314e638f410f81cd075e06a40da4033809601dc01980e5005a023c05380a3005a00a486d8e63019a42ac86f86190086011627e8044814f00b40478029004e1ddc40f80a321b620cc73140a38052173486f408f839a0ebc0fc81a9036a02063ba8c04806700b4014803d039a00cc953823126c101de025888500ee00543c0808501023ff2042c0150321020600a802901ca40a203bc0a3002a40943458d871dfe24fc386404ba0ce012c03b85cd20c901de00a9006809700540259006808b01142f9405380a60012025c04b0c32032c833404ba0b601dc1e5804b0432442c1d780271c8a1f1c079881880973adc229800f089210bc1fa83fb17d61e3c72281cd00960eba03bc885205d019e72f83fb2121014e0e6819d2242067c0d481b5011a023c0f8404b806207e487f402d80ce014c025802d007901b63158504809701dc442904700ee01b4348804b0102021438690a2810b014c03b83cb22163cf2040c053115e019c03b806d0c1e036203bc06700960f2c029910b004e1e04442808500ee075c81e80530f0201b403b86b3010101de033807700d90216033806d0c1e2aec01e806d00ce012c1e5860f1576014c88580270f0203543b9406d80ce014c07a802d00da0214053923d05362012053c06700a6221407a802d00da02140539047027a4352053c0f500ce012c029808509ea00b403683cb221601244578151245a00e401491050ade3694299851d0b7a051c19c81db2159021602983cb22163d0c033804b00a600b403688851cc241341fd8627010901b601e806680a7014c033806d00ef183c55d803c80db019c025805301ea01dc036803c810f031c469406d96f60a6c07b806d0f2901de029805f801e3b6a029c05f110a411c02f8bb1009603d43b4910700a6019c03b90d30c1e428c025876d10520a04033842f21e203743e090ce80ef20146dc807680bf2ec402580f50ed2441c3ba87f300a6019c02f8087058e201495c91bd05362dec0148822810f017c033804b0eda20a404090a9085e43c4042d0d90f820394870408180ce012c1e5860f25422aec0728e63215603340e7405f80ce012c07a876d10521da4883888500be40f4826842f21e2021c824407789ea4c0472d405f900a4ae414d8b7b0179014e02988851d5d014e0728edd00523b52025c04900963b043c08052805b073403083cb000a012455d8b7b075e183c02e8031005a47cc19281c701b6100c44584c480a70214029804b057d014e029806700920734953908c80a70f2c033910b00a603d401e807700ce00f401c876922a60f2c8858049211e017c7934077809241fc7918e4b0dee14248418039004a15bc03b8f7c80a7014c437806680a7014c44280492072019c01e86410f820394040408d846a091c147404b80960124014908c810b01244429034809722140538067011a021402580491576037c072408d80924252042c049212a019c307860b0bf603d4024808d211e0c84042408d8092424a042c08d0e6a139c0f980f080cf005407580c101ea021403390210c3203ec19086fb101e113c072889b03d101162b0804481f7158c81440c18f02019e00a80670109))) (q (q (ReplayFast.packedGroup 6 0x240401e801f0d0e01a40dd81bf0e76002420383fb124200d4594403d800e1a1c10b872900421abc02a88a70c7e501463740359f1e1bbc00e80368033007c00c829b0122396a00cc73b0c1e002400f8005080e004c01a8919167e0fec72f80190a4d00d6002860f0062240439d9133002a004c00f827306be0adc134803d0069001600f8013057a001414d804305560adc87e805928fa03f202cc00911ce016402d8bf900a5016e1fd8bf91eee02ec8344059800e002404b82850fe620fc7308e590c5a387a021c0050062010c16a82db054e023431580b50012015e00390bb281a3f7a021c04320cd014e003905e8087004c002803105760d541af801f057a0a6c01ec03d007f001c9ae90ba807b397c7c987eb01523f7a01bc007001617fc7ed8fbb1fa63d6494c92a10c3213347ee8fe30e163f2a00cc007001617fc72d8e451cb2387c94c92a10c32133472e8e630e163942002c1a1002a00c400f8013000a0f0c0d49411070e0064473803721fa002201bc0070eee207c7688dfd0f5e3b6a00cc01f002a084401883c3048e0064a08801303f2239c87e8009006e10bc3b6804d0f16113c4758058806f001c3b9888f10da427a00cc04305de02fc04a4005800e00641ab836506c60e9c018803f027e05cc0bd8145006e0bb401e8269049625142b980050b12180c029403d800e004c01f801906ae0d8c09f817b06ca00f413491cd000a015c23b403d800e004c01f801906ae0d8c09f8173006e0d941d380150062007c01e821f03ca02640b1800500af179c2f6860309be014e35790d0807b004c0fc801f11ce00e201bc01906ae0a5c30192008033000c07f80158062442c01b85fd002a48f40d0819f0ba2085412380930a8200f404e40158062442c2fe807b10ce01b43c08057019e014c00a8029005a024c00c88b280af00dc13981bd011a0d7c0358089027d014e88585fd00f6067443380370f0206bc0678053224e22cc059862b06be01c4467814480a7442c2fe807b033a00dc01e835f00d610fc09f403da21618042fe942d0f0218ac0318093092202cc029920e8063147c0e580310026007c43a8bdf006500e66af800a8067001c00490bb21ba019c9ae885e8063183c4dd401f803e43441098005039a004c5ef80a529160ebc30780330a0a01740189337000e0b840da8ad708060e2c2ef8515021100ce00181cd033e0adc1d7801f23ba06d415e948b00120294307829b001a004c0198bf920c500ce00386330302017a00fc00b039a0184109801315764a9c056913716f60ebc307807d053607e405091eb03820aec0a7808f03fe18949b04013800e00cc0098abb039a084ca4583af023e2dcc0fc801f2402009a00fc0090072435a009c007001600cc00f806f013e009c8b381f916e606fca0080f905c2465c112803d002600a40ba8bb102120404273810b00f24bfc6c592fb0a1e1ecc10f814903be1f843c6882d107e015c25a83d707a6016c4468dfc80f3002c004824510321f74631807383c2419202bc0071da242e443e909e804b002c0f69066803f00cc0098025003e009c01e919700de459c15c81f923220524039876d0f16391402b8eb680e701bc8b381f916e606fc0198013004a007c0138029007a002c0728edd0272398a037c033005200f4039806e803f09a400f407383da002a037c0330026419a019c0030066009403790d116e6459c0df81c903f211a488a8e5b1daa04e40548f3c80670094868800316e60ae45ef81cd006501be00181cd022e08f2031d10b0bfa020a025c007216d011627384f107e2002201cc04b0015004e1548012805f111c11682a700e5007e0018029007e48042fe860110ce007c07c822d09f200b4920807b05760d7c1b08079028900b65ef816a803f084c2fe803f074e05e42a0808b1171006690785b3053d0056003821922ca0ebc0128039247a00a400c82bb24020d541af814500e20b2c35285ca802300545d89021002a40540088007001600548129019003e3d8c266802d085a10bc753800d043248f480391ad053604cc814401f800e005480c940105723a9c0b7842f23e6038c01484cb01a640a2008c0070022005480a9025001a007c1358009203250347d4887f1dfe00bc0bf8ea7085e00b47b1916716e6212c20d8029016100b6003901901ce00a48144011802a4094008808501ae50047b140238ea241aa005c0030172008c060904b005a0024051804516e606fc7d8800b0c8d011601180c1005a00240518f6b06323ec2011c02d0012028c01181bf100e04b48264023805a002405e904b17be028c011904710be413430792b70ce240f445e8f0700c60adc0464023814613347b5800b899600b400480c1017a412c00580a30572459c07181f90216008c3c2881507ae01bc82387af008a018c82640c1818238f205ec0c1005a02f4004400b802a002c060c0151ffa00b400480a3018250347d840c1839a201c826802d001204b4051402d81721844016803d014a412a016cbb101721844051904b208e40f45939343005902e600a8ffc816f1d740e586150b1a47941248065045a0f0c91f82b7276a300414940a3800e4102037d0472802412a009c0c9045900260048ec100de004c82c407d80fa02da037c0a305022ec483e908d00524244217905903ce02e48b381f927564252036c5fd0c06) (ReplayFast.packedGroup 5 0x239c00580e51f2d00064738781099a1844000876d0f0a45fc63b8e451d6e139c03f400f878e476c009801f11ce396c3bb80010eda21043c2917f1daa184403f84e7005612d2001c0050022004c00f80030032072c00a80251b1614841c5800f1e7a396c03b8ed4804b009400c80031e7a06fc004801f1cb6004c00f88e707f6434401887fb219e03a476a4015802200140018013003e239c00a80090096396c1fd8aef1fb5005600880050c2200640098025037e000c00f802d000e239c85b8e5b002a3f6c9fd90d2805b001c0018013216e00ae2668f8e804b000c22d90d08033001c00c8025023e06dc8908064804b000c868845b1e7a21d40048013003e239c01890ce803300ec001c013003e000c2238bdf0049000e009801f0032116c0018875005a002401388e7006200aa016c007023e06dc124809b00c900ae00380090eee207c72e90b90f6e1ebc39b883121b1000e00c845b003e004c01680092686000c0038d8b078e185400d929b0492019409883c303b60adc39493e700aa18f2001c00b0006001c6c5821f0c22009c473911107160e34290812300661dc42e98035228a00ac7228f7720be41ac08693f9099a1bf402884b4806b002c1e385091cc601dc8ed8edc806701cc005402d837e006422d80270026007c47383df005a00c472e83fb0f6e1fec39b87811dad00c6003800b0eee207c1ef862710661b942338e58805b072400c8007023e06f4124802d0459006600380270026007c47384e1003200c40048407006600fc0338933015900ce3bb8e5f21ae207c41940318b1a000c00386111b164444010838d012607bc6e3852101890066009801f003200bc012c8e70052009200cc00b074e0064009801f11ce00c415d81a103f200cc00e80811b1500ce009801f11ce02bc01240318bfe007c39d8697003a362c05b836f01920664614401d8026007c019401980c2004c4a683a7033e083c15d4005a1fa001200ac3c721a202ac01b8f8f003a13341fa804518ed00160038011000a00c4009801f00120054019845b006a396485e905f1f1a0fec13a80191fa500d60088013003e001400a8031226600244738035281a00647134035825a43647ca90d3019a1edc9fc90a9089e152430c818e803314343774015800a183c0dd81bf00622404a3e800922660054009801f003200d4343803d00d2396c1fd8f8f003a1bbc7ed4035800a183c0de821f037606fc39d80150026007c4738e5f07f63b64005800700721dc407085d320ce3e4c85d879f009e0a0c03a4019800e0014004801f080e004c00c84e11cbe0fec01f8b74803300640098015000a44cc307947d0062)) (q (ReplayFast.packedGroup 3 0x4c00f800907f6239c372800b025a119c730860f010d005602b82e7000e437409690ba801b003439d801c800300440028003000e000485b80070002005400690ba802b004c00f88e70002014c005800701ca11bc85d40018002003e0138f3c8003003c00082d5005d000600783c7057a004c00f88e70052476c00a80010032186400d80470016008c72e8e6304521c62011c00b01ca436c0538edc8033002c000800f002a13341e391db00520af4009801f11ce006442084b509ce4b4c22780e52156013476e401980161fd45f491bd1cc5000600780150052004c00f88e700021844011905a802b00a4009801f1eee) (q (ReplayFast.packedGroup 2 0x3c00382bd002e0024009801f11ce1dd40eb87f30032417c0058007237a0a2418d909f217e1e0402440198016002415e8013003e239c577812d003246f400d860f05ce1a1c7e580211fb5006e869802921c1006600f801320d2001c17380411eb1005e00380090026007c47383fb079e1ddc41780171cb2) (ReplayFast.packedGroup 0 0x8800500060004004800d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31770 : (runProg 6 (evenMask 217) (s31770,get4 s31770 0) p31770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [63] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h52 h66 h67 h73 h77 h82 h98 h116
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s31770 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3613,Z7579,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u82 Z1122 82),Z4926,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R Z1843 u52 52),Z5859,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2516 113),Z6727,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3857,(R Z7773 u58 58),(R (R Z326 u3 3) u5 5)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨Z2029,Z6142,Z2029,Z2029⟩,⟨Z2890,Z6901,Z2890,Z2890⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4228,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5453,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,(R (R Z6428 u52 52) u116 116),Z2224,Z2224⟩,⟨(R (R Z3131 u53 53) u57 57),Z7109,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z769,Z4754,Z769,Z769⟩,⟨(R u96 Z1601 96),Z5686,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z6598,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,(R Z7260 u54 54),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3656,(R (R (R Z7618 u52 52) u54 54) u116 116),(R Z164 u3 3)⟩,⟨Z1149,Z4984,Z1149,Z1149⟩,⟨Z1912,Z5994,Z1912,Z1912⟩,⟨(R u113 Z2720 113),Z6763,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z3877,(R Z7798 u54 54),Z354⟩,⟨(R (R Z1333 u18 18) u58 58),Z5147,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u112 Z2070 112),Z6182,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2979,(R Z6929 u58 58),Z2979,Z2979⟩⟩,⟨⟨Z606,Z4476,Z606,Z606⟩,⟨Z1484,Z5543,Z1484,Z1484⟩,⟨Z2242,Z6466,Z2242,Z2242⟩,⟨(R (R Z3184 u54 54) u58 58),Z7127,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4778,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1637 32),Z5728,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2403 48),Z6626,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3418,(R Z7290 u58 58),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3706,(R (R Z7667 u52 52) u116 116),(R u65 Z232 65)⟩,⟨Z1188,Z5028,Z1188,Z1188⟩,⟨Z1970,Z6052,Z1970,Z1970⟩,⟨Z2787,Z6828,Z2787,Z2787⟩⟩,⟨⟨Z405,Z4016,(R Z7823 u54 54),Z405⟩,⟨Z1371,Z5176,Z1371,Z1371⟩,⟨Z2130,Z6231,Z2130,Z2130⟩,⟨Z3026,(R (R Z7003 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4604,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u77 Z1512 77),Z5589,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2285 112),Z6506,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3250,(R (R (R Z7160 u52 52) u58 58) u116 116),Z3250,Z3250⟩⟩,⟨⟨Z995,Z4828,Z995,Z995⟩,⟨(R u96 Z1656 96),Z5777,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),(R (R Z6659 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3460,Z7351,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z283,Z3764,(R Z7715 u58 58),Z283⟩,⟨(R u32 Z1210 32),Z5066,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z6094,Z2009,Z2009⟩,⟨Z2833,(R (R Z6872 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4140,(R (R Z7842 u52 52) u116 116),(R (R Z507 u66 66) u73 73)⟩,⟨Z1403,Z5262,Z1403,Z1403⟩,⟨(R Z2186 u98 98),Z6286,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3052,(R (R Z7028 u54 54) u58 58),Z3052,Z3052⟩⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨(R u96 Z1558 96),Z5636,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,Z6574,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7220,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4900,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1770,Z5828,Z1770,Z1770⟩,⟨(R u112 Z2475 112),Z6694,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3524,(R (R Z7386 u52 52) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3617,Z7584,(R u1 Z37 1)⟩,⟨(R u82 Z1128 82),Z4932,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5871,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2613 113),Z6736,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z3862,(R Z7779 u58 58),Z334⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5125,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R (R Z6148 u52 52) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z6908,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4288,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5484,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R Z6438 u58 58),Z2229,Z2229⟩,⟨Z3140,(R Z7113 u54 54),Z3140,Z3140⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4761,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),Z5696,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,(R Z7269 u58 58),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z186,Z3665,(R (R Z7622 u52 52) u116 116),Z186⟩,⟨Z1164,Z4995,Z1164,Z1164⟩,⟨Z1922,(R (R Z6008 u52 52) u116 116),Z1922,Z1922⟩,⟨Z2731,(R Z6774 u54 54),Z2731,Z2731⟩⟩,⟨⟨Z360,Z3881,(R (R Z7806 u52 52) u116 116),Z360⟩,⟨(R u82 Z1341 82),Z5155,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u112 Z2076 112),Z6190,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),Z6967,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z617,Z4520,Z617,Z617⟩,⟨(R u77 Z1498 77),Z5561,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2249 48),(R (R Z6472 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3202,(R Z7140 u54 54),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4798,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1644 96),Z5736,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,(R (R Z7326 u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3716,(R (R Z7674 u52 52) u116 116),(R u65 Z239 65)⟩,⟨Z1192,Z5040,Z1192,Z1192⟩,⟨Z1974,Z6066,Z1974,Z1974⟩,⟨Z2807,Z6838,Z2807,Z2807⟩⟩,⟨⟨Z472,Z4048,Z7828,Z472⟩,⟨Z1380,Z5192,Z1380,Z1380⟩,⟨(R Z2135 u73 73),Z6250,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3038,(R Z7011 u54 54),Z3038,Z3038⟩⟩,⟨⟨Z671,Z4632,Z671,Z671⟩,⟨(R u32 Z1522 32),Z5610,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6514 u54 54),Z2295,Z2295⟩,⟨Z3254,(R Z7165 u54 54),Z3254,Z3254⟩⟩,⟨⟨(R u82 Z1016 82),Z4848,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5788,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2458 48),(R (R Z6666 u52 52) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,Z7369,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z293,Z3823,(R (R Z7721 u52 52) u116 116),Z293⟩,⟨(R u32 Z1219 32),Z5072,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z6106,Z2016,Z2016⟩,⟨Z2837,(R Z6876 u54 54),Z2837,Z2837⟩⟩,⟨⟨Z512,Z4164,(R (R Z7847 u54 54) u58 58),Z512⟩,⟨Z1407,Z5287,Z1407,Z1407⟩,⟨Z2191,Z6404,Z2191,Z2191⟩,⟨Z3081,(R Z7034 u58 58),Z3081,Z3081⟩⟩,⟨⟨(R Z745 u13 13),Z4734,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1572,Z5642,Z1572,Z1572⟩,⟨(R u77 Z2337 77),(R (R Z6580 u52 52) u116 116),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3319,Z7230,Z3319,Z3319⟩⟩,⟨⟨Z1077,Z4907,Z1077,Z1077⟩,⟨Z1796,Z5833,Z1796,Z1796⟩,⟨(R u112 Z2479 112),(R Z6705 u58 58),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3536,(R Z7390 u54 54),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3632,Z7601,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u82 Z1134 82),Z4936,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1873,Z5954,Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R Z6743 u54 54),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z342,Z3869,(R (R (R Z7784 u52 52) u58 58) u116 116),Z342⟩,⟨(R (R Z1301 u73 73) u81 81),Z5131,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z6156,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),(R Z6912 u54 54),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z588,Z4388,Z588,Z588⟩,⟨(R u96 Z1451 96),Z5524,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2234,Z6446,Z2234,Z2234⟩,⟨Z3151,Z7119,Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4767,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1624,Z5704,Z1624,Z1624⟩,⟨(R u112 Z2385 112),(R Z6612 u54 54),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,(R (R Z7279 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3672,(R Z7638 u54 54),(R (R Z190 u66 66) u67 67)⟩,⟨Z1177,Z5005,Z1177,Z1177⟩,⟨(R u34 Z1937 34),Z6022,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2775,Z6806,Z2775,Z2775⟩⟩,⟨⟨Z382,Z3886,(R Z7812 u58 58),Z382⟩,⟨(R u82 Z1348 82),Z5159,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6210 u52 52) u116 116),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z6977 u54 54),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u77 Z652 77),Z4560,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1503,Z5574,Z1503,Z1503⟩,⟨(R u48 Z2261 48),(R Z6484 u58 58),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3210,Z7148,Z3210,Z3210⟩⟩,⟨⟨Z971,Z4812,Z971,Z971⟩,⟨(R u96 Z1648 96),Z5742,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z6640,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,(R (R Z7337 u52 52) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3735,(R (R Z7679 u54 54) u58 58),Z262⟩,⟨Z1196,Z5053,Z1196,Z1196⟩,⟨Z1978,Z6075,Z1978,Z1978⟩,⟨Z2819,(R (R Z6857 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨(R Z481 u9 9),Z4068,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),(R Z481 u9 9)⟩,⟨Z1394,Z5227,Z1394,Z1394⟩,⟨Z2165,Z6262,Z2165,Z2165⟩,⟨Z3044,(R (R Z7016 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨(R Z695 u13 13),Z4652,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1534 32),Z5616,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,(R Z6522 u58 58),Z2312,Z2312⟩,⟨Z3261,(R Z7171 u58 58),Z3261,Z3261⟩⟩,⟨⟨(R u82 Z1027 82),Z4859,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u34 Z1725 34),Z5805,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2464 48),(R Z6675 u54 54),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3506,Z7375,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3828,(R Z7725 u54 54),(R Z298 u66 66)⟩,⟨(R u96 Z1235 96),Z5098,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z6122,Z2020,Z2020⟩,⟨(R Z2864 u54 54),(R Z6881 u58 58),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z531,Z4184,Z531,Z531⟩,⟨Z1411,Z5312,Z1411,Z1411⟩,⟨Z2204,Z6414,Z2204,Z2204⟩,⟨(R Z3103 u116 116),Z7042,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z749,Z4740,Z749,Z749⟩,⟨(R u32 Z1576 32),Z5656,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2341 77),Z6586,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3323,Z7237,Z3323,Z3323⟩⟩,⟨⟨(R Z1090 u81 81),Z4912,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1815 u67 67),Z5841,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2483 112),Z6713,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3559,(R Z7396 u58 58),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3645,(R (R Z7612 u52 52) u116 116),Z155⟩,⟨(R u82 Z1140 82),Z4971,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5966,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z6747,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3873,(R Z7790 u54 54),(R Z349 u67 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5140,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z6164,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2939 113),Z6921,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z594,Z4424,Z594,Z594⟩,⟨(R u96 Z1458 96),Z5534,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,Z6458,Z2238,Z2238⟩,⟨Z3155,(R Z7123 u54 54),Z3155,Z3155⟩⟩,⟨⟨(R u82 Z920 82),Z4773,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u32 Z1632 32),Z5718,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),(R Z6619 u58 58),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3392,(R Z7283 u54 54),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3699,(R Z7657 u58 58),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1184,Z5022,Z1184,Z1184⟩,⟨Z1958,Z6036,Z1958,Z1958⟩,⟨(R Z2782 u114 114),Z6821,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z391,Z3992,(R (R Z7819 u52 52) u116 116),Z391⟩,⟨(R u82 Z1353 82),Z5166,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6221 u58 58),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z6988,Z3009,Z3009⟩⟩,⟨⟨(R u77 Z659 77),Z4584,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u77 Z1508 77),Z5581,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2275 112),Z6492,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,Z7154,Z3234,Z3234⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4818,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1652 96),Z5764,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z6648,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,Z7341,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3759,(R (R Z7699 u52 52) u116 116),(R Z270 u5 5)⟩,⟨Z1200,Z5059,Z1200,Z1200⟩,⟨Z1996,(R Z6084 u54 54),Z1996,Z1996⟩,⟨Z2827,(R (R Z6863 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨Z498,Z4096,(R (R Z7838 u52 52) u116 116),Z498⟩,⟨Z1399,Z5239,Z1399,Z1399⟩,⟨Z2178,(R (R Z6270 u52 52) u116 116),Z2178,Z2178⟩,⟨Z3048,(R (R (R Z7024 u52 52) u58 58) u116 116),Z3048,Z3048⟩⟩,⟨⟨(R u77 Z704 77),Z4672,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1548 96),Z5623,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,Z6532,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7182 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1044,Z4868,Z1044,Z1044⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5824,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u48 Z2471 48),(R Z6683 u54 54),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,(R Z7380 u58 58),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z309,Z3853,(R Z7731 u58 58),Z309⟩,⟨(R u96 Z1242 96),Z5107,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z6133,Z2025,Z2025⟩,⟨Z2870,(R (R Z6895 u52 52) u116 116),Z2870,Z2870⟩⟩,⟨⟨Z544,Z4212,Z544,Z544⟩,⟨(R u32 Z1419 32),Z5414,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,Z6422,Z2214,Z2214⟩,⟨Z3109,Z7064,Z3109,Z3109⟩⟩,⟨⟨(R u77 Z764 77),Z4745,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1580 32),Z5678,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z6592 u58 58),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R Z7245 u58 58),Z3328,Z3328⟩⟩,⟨⟨Z1095,Z4916,Z1095,Z1095⟩,⟨(R u34 Z1820 34),Z5849,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2511 113),Z6720,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7570,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3614,Z7580,(R u65 Z30 65)⟩,⟨Z1124,Z4929,Z1124,Z1124⟩,⟨(R (R Z1865 u98 98) u116 116),Z5862,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u113 Z2518 113),(R Z6728 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z3859,Z7775,Z328⟩,⟨Z1255,Z5117,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z6144,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2891 u116 116),Z6904,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4232,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5455,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2225,(R Z6432 u54 54),Z2225,Z2225⟩,⟨Z3132,Z7110,Z3132,Z3132⟩⟩,⟨⟨Z770,Z4757,Z770,Z770⟩,⟨(R u96 Z1602 96),Z5691,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z6600,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R Z7262 u58 58),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3658,(R (R Z7619 u52 52) u116 116),(R Z165 u3 3)⟩,⟨Z1151,Z4985,Z1151,Z1151⟩,⟨Z1918,Z5998,Z1918,Z1918⟩,⟨(R u113 Z2724 113),Z6766,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z356,Z3878,(R (R (R Z7803 u52 52) u54 54) u116 116),Z356⟩,⟨(R u82 Z1335 82),Z5148,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u112 Z2071 112),Z6184,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,Z6931,Z2985,Z2985⟩⟩,⟨⟨Z612,Z4488,Z612,Z612⟩,⟨(R Z1489 u13 13),Z5547,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2243 48),Z6468,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3189,Z7137,Z3189,Z3189⟩⟩,⟨⟨Z936,Z4779,Z936,Z936⟩,⟨(R u32 Z1639 32),Z5730,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2404 48),Z6627,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,Z7323,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3708,(R Z7668 u54 54),(R u65 Z233 65)⟩,⟨Z1189,Z5030,Z1189,Z1189⟩,⟨(R Z1971 u98 98),Z6054,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2795,Z6831,Z2795,Z2795⟩⟩,⟨⟨Z459,Z4020,(R (R Z7824 u54 54) u58 58),Z459⟩,⟨Z1374,Z5177,Z1374,Z1374⟩,⟨(R Z2131 u73 73),Z6242,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3029,(R Z7004 u54 54),Z3029,Z3029⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4616,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1514,Z5591,Z1514,Z1514⟩,⟨(R u112 Z2286 112),Z6508,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3251,(R (R Z7161 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R Z1010 u18 18),Z4837,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u96 Z1657 96),Z5778,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R (R Z6660 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3462,Z7352,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z287,Z3820,(R (R (R Z7718 u52 52) u54 54) u116 116),Z287⟩,⟨(R u32 Z1215 32),Z5067,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2013,Z6096,Z2013,Z2013⟩,⟨Z2834,(R (R Z6873 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4148,(R (R Z7843 u54 54) u58 58),(R (R Z509 u66 66) u73 73)⟩,⟨Z1404,Z5269,Z1404,Z1404⟩,⟨(R Z2187 u98 98),Z6288,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3075 u58 58),(R Z7029 u54 54),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z723,Z4720,Z723,Z723⟩,⟨(R u96 Z1559 96),Z5637,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,Z6576,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7221 u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4903,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5830,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6696,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3525,(R (R Z7387 u52 52) u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3618,Z7597,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1129,Z4933,Z1129,Z1129⟩,⟨(R Z1869 u116 116),Z5872,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2614 113),Z6740,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,Z3863,Z7781,Z335⟩,⟨Z1281,Z5127,Z1281,Z1281⟩,⟨(R u48 Z2041 48),(R Z6150 u54 54),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),Z6909,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4344,Z565,Z565⟩,⟨(R u96 Z1445 96),Z5505,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,(R Z6440 u58 58),Z2230,Z2230⟩,⟨Z3141,Z7114,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4762,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z5697,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R Z6608 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,Z7271,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z187,Z3666,(R Z7623 u54 54),Z187⟩,⟨Z1167,Z4996,Z1167,Z1167⟩,⟨Z1923,Z6014,Z1923,Z1923⟩,⟨Z2762,Z6775,Z2762,Z2762⟩⟩,⟨⟨Z374,Z3882,(R (R Z7807 u52 52) u116 116),Z374⟩,⟨(R u82 Z1342 82),Z5156,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2079,Z6198,Z2079,Z2079⟩,⟨(R Z2994 u114 114),Z6969,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u77 Z646 77),Z4524,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1499,Z5563,Z1499,Z1499⟩,⟨(R u48 Z2254 48),(R Z6474 u54 54),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3206,Z7144,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4799,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5737,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),(R Z6633 u54 54),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,Z7328,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z247,Z3719,(R (R (R Z7675 u52 52) u58 58) u116 116),Z247⟩,⟨Z1193,Z5041,Z1193,Z1193⟩,⟨(R Z1975 u98 98),Z6070,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6848,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z475,Z4052,Z7829,Z475⟩,⟨Z1383,Z5213,Z1383,Z1383⟩,⟨Z2136,Z6252,Z2136,Z2136⟩,⟨Z3041,Z7012,Z3041,Z3041⟩⟩,⟨⟨Z689,Z4636,Z689,Z689⟩,⟨(R u32 Z1523 32),Z5611,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R Z6516 u54 54),Z2300,Z2300⟩,⟨Z3255,(R Z7166 u54 54),Z3255,Z3255⟩⟩,⟨⟨(R u82 Z1017 82),Z4850,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5797,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2460 48),(R (R Z6668 u52 52) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3501,(R (R Z7371 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3824,(R (R Z7722 u52 52) u116 116),(R Z294 u66 66)⟩,⟨(R u32 Z1221 32),Z5092,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z6108,Z2017,Z2017⟩,⟨Z2838,(R Z6877 u54 54),Z2838,Z2838⟩⟩,⟨⟨Z518,Z4168,(R Z7848 u54 54),Z518⟩,⟨Z1408,Z5291,Z1408,Z1408⟩,⟨Z2193,Z6406,Z2193,Z2193⟩,⟨Z3082,(R Z7035 u58 58),Z3082,Z3082⟩⟩,⟨⟨(R Z746 u13 13),Z4736,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1573 32),Z5646,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,(R Z6582 u54 54),Z2338,Z2338⟩,⟨Z3320,(R (R Z7232 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z1082,Z4908,Z1082,Z1082⟩,⟨Z1812,Z5836,Z1812,Z1812⟩,⟨(R u112 Z2480 112),(R Z6707 u58 58),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3553,(R Z7391 u54 54),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3641,Z7603,Z141⟩,⟨Z1137,Z4940,Z1137,Z1137⟩,⟨(R (R Z1892 u33 33) u53 53),Z5956,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2626 u116 116),Z6744,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z346,Z3870,(R (R Z7785 u52 52) u116 116),Z346⟩,⟨(R Z1302 u81 81),Z5137,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2048 48),(R Z6158 u58 58),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2934 113),(R Z6914 u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z590,Z4392,Z590,Z590⟩,⟨(R u96 Z1452 96),Z5526,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,⟨Z3152,Z7120,Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4769,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5706,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z6614,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,(R (R (R Z7280 u52 52) u58 58) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3679,Z7639,(R (R Z191 u66 66) u67 67)⟩,⟨Z1178,Z5014,Z1178,Z1178⟩,⟨(R Z1948 u54 54),Z6026,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2776,Z6811,Z2776,Z2776⟩⟩,⟨⟨Z383,Z3976,(R Z7815 u58 58),Z383⟩,⟨Z1349,Z5160,Z1349,Z1349⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6212 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,Z6984,Z2999,Z2999⟩⟩,⟨⟨(R u77 Z653 77),Z4564,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u77 Z1504 77),Z5576,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2269 112),Z6486,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,(R Z7149 u58 58),Z3211,Z3211⟩⟩,⟨⟨Z980,Z4814,Z980,Z980⟩,⟨(R u96 Z1649 96),Z5749,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R Z6641 u58 58),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R Z7338 u54 54),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3739,(R Z7680 u54 54),Z263⟩,⟨Z1197,Z5056,Z1197,Z1197⟩,⟨Z1989,(R (R Z6078 u52 52) u116 116),Z1989,Z1989⟩,⟨Z2821,(R Z6858 u54 54),Z2821,Z2821⟩⟩,⟨⟨(R Z483 u9 9),Z4080,(R (R (R Z7835 u52 52) u54 54) u116 116),(R Z483 u9 9)⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨Z2166,Z6264,Z2166,Z2166⟩,⟨Z3045,Z7021,Z3045,Z3045⟩⟩,⟨⟨Z697,Z4656,Z697,Z697⟩,⟨(R u32 Z1535 32),Z5618,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2318 u13 13),(R Z6524 u58 58),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3262,Z7172,Z3262,Z3262⟩⟩,⟨⟨(R u82 Z1029 82),Z4860,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5809,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u48 Z2465 48),(R Z6676 u54 54),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,(R (R Z7377 u52 52) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3829,(R Z7727 u58 58),(R Z299 u66 66)⟩,⟨(R u96 Z1236 96),Z5101,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2022,Z6124,Z2022,Z2022⟩,⟨(R Z2865 u52 52),(R Z6882 u58 58),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4188,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1412,Z5332,Z1412,Z1412⟩,⟨Z2205,Z6416,Z2205,Z2205⟩,⟨(R Z3104 u116 116),(R (R Z7047 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u77 Z761 77),Z4742,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u32 Z1577 32),Z5662,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,⟨Z3325,Z7240,Z3325,Z3325⟩⟩,⟨⟨(R Z1091 u81 81),Z4913,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1817 u67 67),Z5842,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2484 112),Z6714,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3560,Z7397,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3647,Z7614,Z158⟩,⟨Z1141,Z4978,Z1141,Z1141⟩,⟨Z1899,Z5978,Z1899,Z1899⟩,⟨(R u113 Z2714 113),Z6753,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3874,Z7793,(R Z351 u67 67)⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z6167,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2942,Z6924,Z2942,Z2942⟩⟩,⟨⟨Z595,Z4432,Z595,Z595⟩,⟨Z1466,Z5536,Z1466,Z1466⟩,⟨Z2239,Z6462,Z2239,Z2239⟩,⟨Z3156,Z7124,Z3156,Z3156⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4774,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u32 Z1633 32),Z5724,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),(R Z6620 u58 58),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,(R Z7285 u54 54),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3701,Z7659,(R u65 Z226 65)⟩,⟨Z1185,Z5023,Z1185,Z1185⟩,⟨Z1959,Z6038,Z1959,Z1959⟩,⟨(R Z2783 u114 114),Z6822,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z392,Z3996,(R (R (R Z7820 u52 52) u58 58) u116 116),Z392⟩,⟨Z1356,Z5171,Z1356,Z1356⟩,⟨Z2110,Z6226,Z2110,Z2110⟩,⟨Z3018,(R Z6989 u58 58),Z3018,Z3018⟩⟩,⟨⟨(R u77 Z660 77),Z4588,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u77 Z1509 77),Z5582,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2279 112),Z6498,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3235,Z7157,Z3235,Z3235⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4821,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1653 96),Z5766,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6654 u52 52) u54 54) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3454,(R (R Z7347 u52 52) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3760,(R (R Z7706 u52 52) u116 116),(R Z272 u5 5)⟩,⟨(R u32 Z1203 32),Z5063,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2002,Z6086,Z2002,Z2002⟩,⟨Z2829,(R (R (R Z6869 u52 52) u54 54) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z501,Z4100,(R (R Z7839 u52 52) u116 116),Z501⟩,⟨Z1400,Z5240,Z1400,Z1400⟩,⟨Z2181,(R (R Z6272 u52 52) u116 116),Z2181,Z2181⟩,⟨Z3049,(R (R Z7025 u52 52) u116 116),Z3049,Z3049⟩⟩,⟨⟨(R u77 Z705 77),Z4688,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1549 96),Z5624,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2328 77),Z6569,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7184,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4878,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5825,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2472 112),(R Z6684 u54 54),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3519,(R (R (R Z7383 u52 52) u54 54) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z310,Z3854,Z7769,Z310⟩,⟨(R u96 Z1244 96),Z5109,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2026,Z6134,Z2026,Z2026⟩,⟨Z2876,(R Z6896 u54 54),Z2876,Z2876⟩⟩,⟨⟨Z545,Z4216,Z545,Z545⟩,⟨(R u32 Z1420 32),Z5417,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z6424,Z2217,Z2217⟩,⟨Z3115,Z7099,Z3115,Z3115⟩⟩,⟨⟨(R u77 Z765 77),Z4750,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1582 32),Z5679,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z6594,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,Z7247,Z3331,Z3331⟩⟩,⟨⟨Z1098,Z4922,Z1098,Z1098⟩,⟨(R u34 Z1822 34),Z5852,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2512 113),Z6723,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,Z7571,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3615,Z7581,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u82 Z1126 82),Z4930,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R Z1866 u98 98),Z5865,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6729,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z329,Z3860,(R (R Z7776 u52 52) u116 116),Z329⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5118,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),(R (R Z6145 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2892 u116 116),Z6905,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4236,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5464,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z6434,Z2226,Z2226⟩,⟨Z3137,Z7111,Z3137,Z3137⟩⟩,⟨⟨Z775,Z4758,Z775,Z775⟩,⟨(R u96 Z1603 96),Z5692,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z6602,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,(R (R Z7266 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z184,Z3660,(R (R (R Z7620 u52 52) u58 58) u116 116),Z184⟩,⟨Z1160,Z4990,Z1160,Z1160⟩,⟨Z1919,Z6002,Z1919,Z1919⟩,⟨(R u113 Z2725 113),Z6771,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z357,Z3879,(R (R Z7804 u52 52) u116 116),Z357⟩,⟨Z1336,Z5150,Z1336,Z1336⟩,⟨(R u112 Z2073 112),Z6186,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z6959,Z2988,Z2988⟩⟩,⟨⟨Z614,Z4492,Z614,Z614⟩,⟨(R Z1490 u13 13),Z5550,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2247 48),(R (R Z6469 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3192,Z7138,Z3192,Z3192⟩⟩,⟨⟨Z941,Z4782,Z941,Z941⟩,⟨(R u32 Z1642 32),Z5731,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z6628,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3425,Z7324,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3710,(R Z7670 u58 58),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1190,Z5036,Z1190,Z1190⟩,⟨(R Z1972 u98 98),Z6058,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2796,(R (R Z6833 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z470,Z4028,(R Z7825 u54 54),Z470⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨(R Z2133 u73 73),Z6244,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3032,(R Z7006 u58 58),Z3032,Z3032⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4620,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1519,Z5592,Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R (R Z6510 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,(R (R Z7162 u52 52) u116 116),Z3252,Z3252⟩⟩,⟨⟨(R Z1014 u52 52),Z4841,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1658 96),Z5782,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z6662 u52 52) u58 58) u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,(R (R Z7364 u52 52) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z288,Z3821,(R (R Z7719 u52 52) u116 116),Z288⟩,⟨(R u32 Z1216 32),Z5069,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z6098,Z2014,Z2014⟩,⟨Z2835,(R Z6874 u54 54),Z2835,Z2835⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4152,(R Z7844 u54 54),(R (R Z510 u66 66) u73 73)⟩,⟨Z1405,Z5277,Z1405,Z1405⟩,⟨(R Z2188 u98 98),Z6290,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3077 u52 52),(R Z7030 u54 54),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R u96 Z1560 96),Z5638,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2334 77),(R (R Z6577 u52 52) u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7223,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1070,Z4904,Z1070,Z1070⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5831,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6697,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3528,(R Z7388 u54 54),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3619,Z7598,(R u1 Z40 1)⟩,⟨Z1131,Z4934,Z1131,Z1131⟩,⟨(R (R Z1870 u98 98) u116 116),Z5883,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2615 113),Z6741,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z336,Z3866,(R (R (R Z7782 u52 52) u54 54) u116 116),Z336⟩,⟨Z1287,Z5128,Z1287,Z1287⟩,⟨(R u48 Z2044 48),(R Z6152 u54 54),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2928 113),Z6910,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,Z4376,Z567,Z567⟩,⟨(R u96 Z1446 96),Z5508,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2231,Z6442,Z2231,Z2231⟩,⟨Z3145,Z7116,Z3145,Z3145⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4763,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z5699,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z6610 u54 54),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,(R (R Z7272 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3668,Z7636,(R (R Z188 u66 66) u67 67)⟩,⟨Z1173,Z4999,Z1173,Z1173⟩,⟨Z1924,(R Z6018 u58 58),Z1924,Z1924⟩,⟨Z2770,(R Z6776 u58 58),Z2770,Z2770⟩⟩,⟨⟨Z379,Z3883,(R (R Z7809 u54 54) u58 58),Z379⟩,⟨Z1343,Z5157,Z1343,Z1343⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R Z2996 u114 114),Z6971,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u77 Z647 77),Z4528,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u77 Z1500 77),Z5564,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2255 48),Z6478,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3207,Z7145,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4803,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5738,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R Z6636 u54 54),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,Z7330,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z258,Z3721,(R (R Z7676 u52 52) u116 116),Z258⟩,⟨Z1194,Z5042,Z1194,Z1194⟩,⟨(R Z1976 u98 98),Z6073,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6850 u52 52) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z478,Z4056,(R Z7830 u58 58),Z478⟩,⟨Z1388,Z5223,Z1388,Z1388⟩,⟨(R u34 Z2145 34),Z6258,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3042,(R Z7013 u58 58),Z3042,Z3042⟩⟩,⟨⟨(R Z693 u13 13),Z4644,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u32 Z1531 32),Z5612,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,Z6518,Z2301,Z2301⟩,⟨Z3256,(R Z7167 u58 58),Z3256,Z3256⟩⟩,⟨⟨(R u82 Z1018 82),Z4852,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u34 Z1723 34),Z5800,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2461 48),(R (R Z6672 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,Z7373,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3825,(R Z7723 u54 54),(R Z295 u66 66)⟩,⟨(R u96 Z1229 96),Z5094,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z6118,Z2018,Z2018⟩,⟨Z2839,(R Z6878 u58 58),Z2839,Z2839⟩⟩,⟨⟨Z519,Z4172,(R Z7850 u58 58),Z519⟩,⟨Z1409,Z5296,Z1409,Z1409⟩,⟨Z2200,Z6408,Z2200,Z2200⟩,⟨(R Z3100 u116 116),Z7036,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z747 u13 13),Z4737,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1574 32),Z5649,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2339 77),(R Z6584 u54 54),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3321,(R Z7233 u54 54),Z3321,Z3321⟩⟩,⟨⟨Z1083,Z4910,Z1083,Z1083⟩,⟨(R Z1813 u67 67),Z5837,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2481 112),(R Z6708 u58 58),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3555,Z7393,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3642,(R (R Z7606 u52 52) u116 116),Z152⟩,⟨(R u82 Z1138 82),Z4957,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5958,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),(R Z6745 u58 58),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3871,(R (R Z7786 u52 52) u116 116),(R Z347 u67 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5138,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),(R Z6160 u58 58),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z6916,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z591,Z4396,Z591,Z591⟩,⟨(R u96 Z1456 96),Z5529,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,Z6450,Z2236,Z2236⟩,⟨Z3153,Z7121,Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4770,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5707,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z6616,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,(R (R Z7281 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3683,(R (R Z7654 u52 52) u116 116),(R Z193 u66 66)⟩,⟨Z1180,Z5019,Z1180,Z1180⟩,⟨Z1953,Z6030,Z1953,Z1953⟩,⟨Z2780,(R (R Z6812 u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨Z385,Z3980,(R Z7816 u58 58),Z385⟩,⟨(R u82 Z1350 82),Z5163,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6214 u54 54),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z6985,Z3005,Z3005⟩⟩,⟨⟨(R u77 Z654 77),Z4568,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1505,Z5577,Z1505,Z1505⟩,⟨(R u112 Z2273 112),Z6488,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3222,Z7151,Z3222,Z3222⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4816,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1650 96),Z5759,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R Z6642 u58 58),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,Z7339,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z267,Z3756,Z7683,Z267⟩,⟨Z1198,Z5057,Z1198,Z1198⟩,⟨Z1990,(R (R Z6080 u52 52) u116 116),Z1990,Z1990⟩,⟨Z2822,(R Z6860 u58 58),Z2822,Z2822⟩⟩,⟨⟨(R Z484 u9 9),Z4084,(R (R (R Z7836 u52 52) u54 54) u116 116),(R Z484 u9 9)⟩,⟨Z1397,Z5231,Z1397,Z1397⟩,⟨Z2168,Z6266,Z2168,Z2168⟩,⟨Z3046,(R (R (R Z7022 u52 52) u54 54) u116 116),Z3046,Z3046⟩⟩,⟨⟨(R u77 Z702 77),Z4664,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1546 96),Z5619,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u13 13),Z6526,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3264,Z7176,Z3264,Z3264⟩⟩,⟨⟨(R Z1040 u116 116),Z4861,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5816,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u48 Z2467 48),(R (R Z6680 u54 54) u58 58),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3512,(R Z7378 u54 54),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z300,Z3830,Z7728,Z300⟩,⟨(R u96 Z1238 96),Z5105,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2023,Z6126,Z2023,Z2023⟩,⟨(R (R Z2866 u52 52) u54 54),Z6893,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4196,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1413,Z5357,Z1413,Z1413⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨Z3105,Z7052,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z762 77),Z4743,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u32 Z1578 32),Z5665,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z6590 u58 58),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,Z7241,Z3326,Z3326⟩⟩,⟨⟨(R Z1093 u81 81),Z4914,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z6718,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3561,Z7567,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3649,(R Z7615 u58 58),Z159⟩,⟨Z1145,Z4981,Z1145,Z1145⟩,⟨Z1901,Z5982,Z1901,Z1901⟩,⟨(R u113 Z2718 113),Z6756,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3875,(R Z7795 u58 58),(R Z352 u67 67)⟩,⟨Z1310,Z5142,Z1310,Z1310⟩,⟨(R u112 Z2065 112),Z6168,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,(R (R Z6926 u52 52) u116 116),Z2973,Z2973⟩⟩,⟨⟨Z600,Z4436,Z600,Z600⟩,⟨Z1471,Z5538,Z1471,Z1471⟩,⟨Z2240,Z6463,Z2240,Z2240⟩,⟨Z3157,(R Z7125 u58 58),Z3157,Z3157⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4775,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1634 32),Z5726,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨Z3412,Z7288,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3703,(R (R Z7661 u52 52) u116 116),(R u65 Z227 65)⟩,⟨Z1186,Z5024,Z1186,Z1186⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨(R Z2785 u114 114),(R (R Z6823 u52 52) u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z403,Z4008,(R (R Z7821 u52 52) u116 116),Z403⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨Z2112,Z6229,Z2112,Z2112⟩,⟨(R (R Z3023 u51 51) u57 57),Z6990,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z664 77),Z4596,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1510,Z5585,Z1510,Z1510⟩,⟨(R u112 Z2280 112),Z6500,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3236,(R (R (R Z7158 u52 52) u54 54) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4822,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1654 96),Z5767,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6656 u52 52) u54 54) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,(R Z7348 u54 54),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z276,Z3762,(R Z7709 u58 58),Z276⟩,⟨(R u32 Z1206 32),Z5064,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,(R Z6090 u58 58),Z2004,Z2004⟩,⟨Z2830,(R (R Z6870 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z504,Z4120,(R (R (R Z7840 u52 52) u58 58) u116 116),Z504⟩,⟨Z1401,Z5250,Z1401,Z1401⟩,⟨(R Z2183 u98 98),Z6278,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3050,(R (R Z7026 u52 52) u116 116),Z3050,Z3050⟩⟩,⟨⟨(R u77 Z706 77),Z4692,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1556 96),Z5625,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2330 77),Z6570,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7187,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4882,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5826,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2473 112),(R Z6685 u54 54),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3521,(R (R Z7384 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z320,Z3855,(R (R Z7770 u52 52) u116 116),Z320⟩,⟨(R u96 Z1245 96),Z5111,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2027,Z6138,Z2027,Z2027⟩,⟨(R Z2887 u116 116),(R Z6898 u58 58),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z548,Z4220,Z548,Z548⟩,⟨(R u32 Z1425 32),Z5422,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,(R (R Z6425 u52 52) u116 116),Z2219,Z2219⟩,⟨Z3121,Z7100,Z3121,Z3121⟩⟩,⟨⟨(R u77 Z766 77),Z4751,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1599 96),Z5681,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z6596,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z7257,Z3333,Z3333⟩⟩,⟨⟨Z1103,Z4923,Z1103,Z1103⟩,⟨(R u34 Z1831 34),Z5855,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2513 113),(R (R Z6725 u52 52) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3594,(R (R Z7572 u52 52) u116 116),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R (R Z7582 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u82 Z1127 82),Z4931,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5870,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2612 113),Z6730,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z330,Z3861,(R Z7777 u54 54),Z330⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5120,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R (R Z6146 u52 52) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z6906,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4252,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1440 96),Z5473,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,Z6436,Z2228,Z2228⟩,⟨Z3138,(R (R Z7112 u52 52) u116 116),Z3138,Z3138⟩⟩,⟨⟨Z777,Z4760,Z777,Z777⟩,⟨(R u96 Z1604 96),Z5694,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z6604,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R Z7267 u54 54),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z185,Z3663,(R (R Z7621 u52 52) u116 116),Z185⟩,⟨Z1161,Z4993,Z1161,Z1161⟩,⟨Z1920,(R (R Z6006 u52 52) u116 116),Z1920,Z1920⟩,⟨(R u113 Z2726 113),(R (R Z6773 u52 52) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z359,Z3880,(R (R (R Z7805 u52 52) u58 58) u116 116),Z359⟩,⟨(R u82 Z1338 82),Z5151,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u112 Z2074 112),Z6188,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,(R (R Z6965 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z616,Z4512,Z616,Z616⟩,⟨Z1497,Z5560,Z1497,Z1497⟩,⟨(R u48 Z2248 48),(R (R Z6470 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3193,(R (R Z7139 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4787,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1643 96),Z5732,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),(R (R Z6630 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,Z7325,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3715,(R (R (R Z7673 u52 52) u54 54) u116 116),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1191,Z5037,Z1191,Z1191⟩,⟨(R Z1973 u98 98),Z6060,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2797,(R Z6836 u58 58),Z2797,Z2797⟩⟩,⟨⟨Z471,Z4044,(R Z7827 u58 58),Z471⟩,⟨Z1376,Z5191,Z1376,Z1376⟩,⟨(R Z2134 u73 73),Z6246,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3035,(R (R Z7010 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4628,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1520 32),Z5597,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,(R (R Z6512 u52 52) u116 116),Z2292,Z2292⟩,⟨Z3253,(R (R Z7164 u54 54) u58 58),Z3253,Z3253⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4843,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5785,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),(R (R (R Z6664 u52 52) u58 58) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,Z7366,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z289,Z3822,(R (R (R Z7720 u52 52) u58 58) u116 116),Z289⟩,⟨(R u32 Z1218 32),Z5070,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z6102,Z2015,Z2015⟩,⟨Z2836,(R (R Z6875 u54 54) u58 58),Z2836,Z2836⟩⟩,⟨⟨(R Z511 u66 66),Z4160,(R (R Z7846 u54 54) u58 58),(R Z511 u66 66)⟩,⟨Z1406,Z5286,Z1406,Z1406⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R (R Z3078 u52 52) u58 58),Z7033,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z742,Z4733,Z742,Z742⟩,⟨(R u96 Z1561 96),Z5641,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,(R (R Z6578 u52 52) u116 116),Z2335,Z2335⟩,⟨Z3317,(R Z7224 u58 58),Z3317,Z3317⟩⟩,⟨⟨Z1071,Z4906,Z1071,Z1071⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5832,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6700,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3531,(R (R Z7389 u54 54) u58 58),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3620,(R (R Z7599 u52 52) u116 116),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u82 Z1133 82),Z4935,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1871,Z5903,Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R (R Z6742 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z3868,(R (R Z7783 u52 52) u116 116),Z340⟩,⟨Z1293,Z5129,Z1293,Z1293⟩,⟨(R u48 Z2045 48),Z6154,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),(R (R Z6911 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z568,Z4384,Z568,Z568⟩,⟨(R u96 Z1450 96),Z5520,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2233,Z6444,Z2233,Z2233⟩,⟨Z3150,Z7117,Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4764,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z5700,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z6611 u54 54),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3380,(R (R (R Z7278 u52 52) u54 54) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3670,(R (R Z7637 u52 52) u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨Z1175,Z5001,Z1175,Z1175⟩,⟨(R u34 Z1931 34),(R Z6020 u58 58),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2774,Z6778,Z2774,Z2774⟩⟩,⟨⟨Z380,Z3884,(R Z7810 u54 54),Z380⟩,⟨(R u82 Z1347 82),Z5158,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2084,Z6206,Z2084,Z2084⟩,⟨(R Z2997 u114 114),(R (R Z6976 u52 52) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u77 Z648 77),Z4556,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u77 Z1502 77),Z5565,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2259 48),(R Z6482 u58 58),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3208,(R (R Z7146 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z967,Z4805,Z967,Z967⟩,⟨(R u96 Z1647 96),Z5741,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z6638,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,Z7334,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3733,(R (R Z7677 u52 52) u116 116),Z261⟩,⟨Z1195,Z5045,Z1195,Z1195⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,⟨Z2818,(R Z6851 u54 54),Z2818,Z2818⟩⟩,⟨⟨(R Z480 u9 9),Z4064,(R (R (R Z7833 u52 52) u54 54) u116 116),(R Z480 u9 9)⟩,⟨Z1390,Z5225,Z1390,Z1390⟩,⟨(R Z2159 u58 58),Z6260,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3043,Z7014,Z3043,Z3043⟩⟩,⟨⟨(R Z694 u13 13),Z4648,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1532 32),Z5615,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2306,Z6520,Z2306,Z2306⟩,⟨Z3260,Z7169,Z3260,Z3260⟩⟩,⟨⟨Z1021,Z4853,Z1021,Z1021⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5801,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2462 48),(R Z6673 u54 54),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3505,(R Z7374 u58 58),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3827,(R (R Z7724 u54 54) u58 58),(R Z296 u66 66)⟩,⟨(R u96 Z1232 96),Z5096,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,Z6120,Z2019,Z2019⟩,⟨Z2840,Z6879,Z2840,Z2840⟩⟩,⟨⟨Z522,Z4176,(R Z7852 u58 58),Z522⟩,⟨Z1410,Z5309,Z1410,Z1410⟩,⟨Z2203,Z6413,Z2203,Z2203⟩,⟨Z3101,Z7037,Z3101,Z3101⟩⟩,⟨⟨(R Z748 u13 13),Z4739,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1575 32),Z5652,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2340 77),Z6585,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3322,(R Z7235 u58 58),Z3322,Z3322⟩⟩,⟨⟨(R Z1089 u81 81),Z4911,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1814 u67 67),Z5838,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2482 112),Z6712,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3557,(R Z7395 u58 58),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3644,Z7608,Z153⟩,⟨(R u82 Z1139 82),Z4970,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5962,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),Z6746,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3872,(R (R Z7788 u54 54) u58 58),(R Z348 u67 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5139,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z6162,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2937 113),Z6919,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z593,Z4400,Z593,Z593⟩,⟨(R u96 Z1457 96),Z5531,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,Z6452,Z2237,Z2237⟩,⟨Z3154,(R (R Z7122 u52 52) u116 116),Z3154,Z3154⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4771,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1630 32),Z5710,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2388 112),(R Z6618 u58 58),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3390,(R (R Z7282 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3684,(R Z7655 u54 54),(R u65 Z221 65)⟩,⟨Z1181,Z5020,Z1181,Z1181⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R Z2781 u114 114),Z6814,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z386,Z3984,(R (R (R Z7818 u52 52) u54 54) u116 116),Z386⟩,⟨(R u82 Z1351 82),Z5164,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6218,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R (R Z6986 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u77 Z658 77),Z4576,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u77 Z1506 77),Z5580,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2274 112),Z6490,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3233,(R (R Z7152 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R Z984 u81 81),Z4817,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1651 96),Z5761,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),Z6646,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,(R Z7340 u58 58),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3758,(R Z7685 u58 58),(R Z268 u5 5)⟩,⟨Z1199,Z5058,Z1199,Z1199⟩,⟨Z1993,(R Z6082 u54 54),Z1993,Z1993⟩,⟨Z2823,Z6862,Z2823,Z2823⟩⟩,⟨⟨Z497,Z4088,(R (R (R Z7837 u52 52) u58 58) u116 116),Z497⟩,⟨Z1398,Z5234,Z1398,Z1398⟩,⟨Z2172,Z6268,Z2172,Z2172⟩,⟨Z3047,(R (R Z7023 u52 52) u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u77 Z703 77),Z4668,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1547 96),Z5620,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6528,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7177,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1042,Z4866,Z1042,Z1042⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5823,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u48 Z2469 48),(R Z6681 u54 54),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3514,Z7379,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z308,Z3852,(R Z7730 u58 58),Z308⟩,⟨(R u96 Z1241 96),Z5106,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2024,Z6128,Z2024,Z2024⟩,⟨Z2869,Z6894,Z2869,Z2869⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4200,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5362,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,Z6420,Z2212,Z2212⟩,⟨Z3108,(R (R Z7062 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨(R u77 Z763 77),Z4744,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u32 Z1579 32),Z5671,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R Z6591 u58 58),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R (R Z7242 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z1094 u81 81),Z4915,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u34 Z1819 34),Z5846,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2487 112),Z6719,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3564,Z7569,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3651,Z7616,Z161⟩,⟨Z1148,Z4982,Z1148,Z1148⟩,⟨Z1905,Z5986,Z1905,Z1905⟩,⟨(R u113 Z2719 113),(R (R Z6758 u52 52) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z353,Z3876,(R (R Z7797 u52 52) u116 116),Z353⟩,⟨Z1313,Z5144,Z1313,Z1313⟩,⟨(R u112 Z2067 112),Z6170,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2975,(R Z6927 u54 54),Z2975,Z2975⟩⟩,⟨⟨Z605,Z4468,Z605,Z605⟩,⟨Z1477,Z5541,Z1477,Z1477⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨(R Z3182 u54 54),Z7126,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4777,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1636 32),Z5727,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z6624,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3417,Z7289,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3704,(R Z7662 u54 54),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1187,Z5027,Z1187,Z1187⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨(R Z2786 u114 114),(R Z6824 u54 54),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z404,Z4012,(R (R Z7822 u52 52) u116 116),Z404⟩,⟨Z1362,Z5173,Z1362,Z1362⟩,⟨Z2121,Z6230,Z2121,Z2121⟩,⟨(R (R Z3025 u51 51) u57 57),Z6991,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4600,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u77 Z1511 77),Z5588,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2281 112),Z6502,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3248,(R (R Z7159 u52 52) u116 116),Z3248,Z3248⟩⟩,⟨⟨Z989,Z4825,Z989,Z989⟩,⟨(R u96 Z1655 96),Z5772,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),(R (R Z6657 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3458,Z7349,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z281,Z3763,(R (R Z7712 u52 52) u116 116),Z281⟩,⟨(R u32 Z1209 32),Z5065,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,(R Z6092 u58 58),Z2007,Z2007⟩,⟨Z2832,(R (R (R Z6871 u52 52) u58 58) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4124,(R (R (R Z7841 u52 52) u58 58) u116 116),(R (R Z506 u66 66) u73 73)⟩,⟨Z1402,Z5252,Z1402,Z1402⟩,⟨(R Z2184 u98 98),(R Z6284 u58 58),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3051,(R Z7027 u54 54),Z3051,Z3051⟩⟩,⟨⟨(R u77 Z707 77),Z4704,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1557 96),Z5632,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2331 77),Z6572,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7215,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4887,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1765,Z5827,Z1765,Z1765⟩,⟨(R u112 Z2474 112),(R Z6688 u54 54),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3522,(R (R (R Z7385 u52 52) u58 58) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3856,Z7772,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5114,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2028,Z6140,Z2028,Z2028⟩,⟨(R Z2888 u116 116),Z6900,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z557,Z4224,Z557,Z557⟩,⟨(R u32 Z1426 32),Z5423,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R (R Z6426 u52 52) u116 116),Z2223,Z2223⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7101 u52 52) u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z767,Z4752,Z767,Z767⟩,⟨(R u96 Z1600 96),Z5683,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z6597,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R (R Z7259 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z4924,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u34 Z1833 34),Z5856,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2515 113),(R Z6726 u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,Z7576,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31770 ok31770)
